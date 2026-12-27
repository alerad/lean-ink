import Mathlib.Basic.Real.Basic
import Ink.Core.Bezier
import Ink.Figure.Basic
namespace Ink
variable {K R : Type} [Field K]

def Point.lerp (a b : Point K) (t : K) : Point K :=
  ⟨a.x + t*(b.x-a.x), a.y + t*(b.y-a.y)⟩

/-- Centerlines over the ordered coordinate field; no pen width or labels. -/
def Geometry.support [LinearOrder K] : Geometry K → Set (Point K)
  | .point p => {p}
  | .circle c => c.locus
  | .arc a => a.support
  | .line l => l.locus
  | .segment a b => a.lerp b '' Set.Icc 0 1
  | .ray a b => a.lerp b '' Set.Ici 0
  | .cubic a b c d => (Cubic.mk a b c d).evalWith Point.lerp '' Set.Icc 0 1

namespace Figure
def support [LinearOrder K] (d : Figure K R) := ⋃ g ∈ d.geometry, g.support
noncomputable def realSupport (d : Figure ℚ R) :=
  (d.mapScalars fun q : ℚ => (q : ℝ)).support

theorem support_of_geometry_preserved [LinearOrder K] {S : Type}
    (d : Figure K R) (f : Mark K R → Mark K S) (h : ∀ m, (f m).geom = m.geom) :
    (d.mapMarks f).support = d.support := by
  simp [support, geometry, mapMarks, Function.comp_def, h]

@[simp] theorem support_style [LinearOrder K] (d : Figure K R) (f : Stroke → Stroke) :
    (d.style f).support = d.support := by simp [support]
@[simp] theorem support_add [LinearOrder K] (a b : Figure K R) :
    (a+b).support = a.support ∪ b.support := by
  ext x
  simp [support, geometry, or_and_right, exists_or]

def translate (d : Figure K R) (v : K × K) :=
  let p := fun a : Point K => Point.mk (a.x+v.1) (a.y+v.2)
  d.transform (Geometry.transform p (fun l => ⟨l.a,l.b,l.c+l.a*v.1+l.b*v.2⟩)
    (fun c => ⟨p c.center,c.r2⟩) id)

def scale (d : Figure K R) (k : Kˣ) :=
  let p := fun a : Point K => Point.mk (k.val*a.x) (k.val*a.y)
  d.transform (Geometry.transform p (fun l => ⟨l.a,l.b,k.val*l.c⟩)
    (fun c => ⟨p c.center,k.val^2*c.r2⟩) id)

def reflectHorizontal (d : Figure K R) :=
  let p := fun a : Point K => Point.mk a.x (-a.y)
  d.transform (Geometry.transform p (fun l => ⟨l.a,-l.b,l.c⟩)
    (fun c => ⟨p c.center,c.r2⟩) Direction.reverse)

def reflectVertical (d : Figure K R) :=
  let p := fun a : Point K => Point.mk (-a.x) a.y
  d.transform (Geometry.transform p (fun l => ⟨-l.a,l.b,l.c⟩)
    (fun c => ⟨p c.center,c.r2⟩) Direction.reverse)

def quarterTurn (d : Figure K R) :=
  let p := fun a : Point K => Point.mk (-a.y) a.x
  d.transform (Geometry.transform p (fun l => ⟨-l.b,l.a,l.c⟩)
    (fun c => ⟨p c.center,c.r2⟩) id)

def turn (d : Figure K R) (n : ℕ) := quarterTurn^[n] d

@[simp] theorem turn_zero (d : Figure K R) : d.turn 0 = d := rfl
@[simp] theorem turn_turn (d : Figure K R) (n m : ℕ) :
    (d.turn n).turn m = d.turn (m+n) := (Function.iterate_add_apply _ _ _ _).symm
@[simp] theorem turn_add (a b : Figure K R) (n : ℕ) :
    (a+b).turn n = a.turn n + b.turn n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [turn,Function.iterate_succ_apply'] at *
    rw [ih]
    ext; simp [quarterTurn,transform,mapMarks]

@[simp] theorem mirror_twice (d : Figure K R) : d.reflectHorizontal.reflectHorizontal = d := by
  apply Figure.ext
  simp only [reflectHorizontal,transform,mapMarks,List.map_map]
  apply map_self
  intro m
  cases m with | mk g => cases g <;> simp [Geometry.transform]

@[simp] theorem turn_four (d : Figure K R) : d.turn 4 = d := by
  apply Figure.ext
  simp only [turn,Function.iterate_succ_apply',Function.iterate_zero_apply,quarterTurn,
    transform,mapMarks,List.map_map]
  apply map_self
  intro m
  cases m with | mk g => cases g <;> simp [Function.comp_def, Geometry.transform]
end Figure
end Ink
