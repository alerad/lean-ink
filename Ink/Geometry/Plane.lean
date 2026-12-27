import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.SimpleRing.DivisionRing
import Ink.Core.Affine
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

/- Exact incidence conventions and proofs adapted from lean-compass/Compass/Plane. -/
namespace Ink


/-- A point of the plane `K × K`. -/
@[ext] structure Point (K : Type*) where
  x : K
  y : K
  deriving DecidableEq, Repr

namespace Point
variable {K : Type*}
def toProd (p : Point K) := (p.x,p.y)
def ofProd (p : K × K) : Point K := ⟨p.1,p.2⟩
def prodEquiv : Point K ≃ K × K := ⟨toProd,ofProd,fun _ => rfl,fun _ => rfl⟩
@[simp] theorem ofProd_toProd (p : Point K) : ofProd p.toProd = p := rfl
@[simp] theorem toProd_ofProd (p : K × K) : (ofProd p).toProd = p := rfl
end Point

def Affine2.applyPoint {K : Type*} [Mul K] [Add K] (m : Affine2 K) (p : Point K) :=
  Point.ofProd (m.apply p.toProd)

/-- The line `a x + b y = c`. -/
@[ext] structure Line (K : Type*) where
  a : K
  b : K
  c : K
  deriving DecidableEq, Repr

/-- A circle: its centre and its squared radius. -/
@[ext] structure Circle (K : Type*) where
  center : Point K
  r2 : K
  deriving DecidableEq, Repr

variable {K : Type*} [Field K]

/-- Squared distance. -/
def dist2 (p q : Point K) : K := (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2

theorem dist2_comm (p q : Point K) : dist2 p q = dist2 q p := by unfold dist2; ring

namespace Line

/-- `p` lies on `L`. -/
def On (L : Line K) (p : Point K) : Prop := L.a * p.x + L.b * p.y = L.c

instance [DecidableEq K] (L : Line K) (p : Point K) : Decidable (L.On p) :=
  inferInstanceAs (Decidable (_ = _))

/-- `a² + b²`: a line can be crossed with a circle when this is nonzero. -/
def norm2 (L : Line K) : K := L.a ^ 2 + L.b ^ 2

/-- The line through two points. -/
def through (p q : Point K) : Line K :=
  ⟨q.y - p.y, p.x - q.x, (q.y - p.y) * p.x + (p.x - q.x) * p.y⟩

theorem on_through_left (p q : Point K) : (through p q).On p := by
  simp only [On, through]

theorem on_through_right (p q : Point K) : (through p q).On q := by
  simp only [On, through]; ring

theorem norm2_through (p q : Point K) : (through p q).norm2 = dist2 p q := by
  simp only [norm2, through, dist2]; ring

end Line

namespace Circle

/-- `p` lies on `C`. -/
def On (C : Circle K) (p : Point K) : Prop := dist2 C.center p = C.r2

instance [DecidableEq K] (C : Circle K) (p : Point K) : Decidable (C.On p) :=
  inferInstanceAs (Decidable (_ = _))

/-- The collapsing compass: centre `o`, through `p`. -/
def through (o p : Point K) : Circle K := ⟨o, dist2 o p⟩

/-- The non-collapsing compass: centre `o`, opening `|ab|`. -/
def compass (o a b : Point K) : Circle K := ⟨o, dist2 a b⟩

theorem on_through (o p : Point K) : (through o p).On p := rfl

end Circle

/-- Three points are collinear. -/
def Col (p q r : Point K) : Prop := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x) = 0

instance [DecidableEq K] (p q r : Point K) : Decidable (Col p q r) :=
  inferInstanceAs (Decidable (_ = _))

theorem col_iff_on_through (p q r : Point K) : Col p q r ↔ (Line.through p q).On r := by
  simp only [Col, Line.On, Line.through]
  constructor <;> intro h <;> linear_combination -h


section
variable {K L : Type*} (f : K → L)
def Point.map (p : Point K) : Point L := ⟨f p.x, f p.y⟩
def Line.map (M : Line K) : Line L := ⟨f M.a, f M.b, f M.c⟩
def Circle.map (C : Circle K) : Circle L := ⟨C.center.map f, f C.r2⟩

end


variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

@[simp] theorem Point.map_x (p : Point K) : (p.map f).x = f p.x := rfl
@[simp] theorem Point.map_y (p : Point K) : (p.map f).y = f p.y := rfl
@[simp] theorem Line.map_a (M : Line K) : (M.map f).a = f M.a := rfl
@[simp] theorem Line.map_b (M : Line K) : (M.map f).b = f M.b := rfl
@[simp] theorem Line.map_c (M : Line K) : (M.map f).c = f M.c := rfl
@[simp] theorem Circle.map_center (C : Circle K) : (C.map f).center = C.center.map f := rfl
@[simp] theorem Circle.map_r2 (C : Circle K) : (C.map f).r2 = f C.r2 := rfl

theorem dist2_map (p q : Point K) : dist2 (p.map f) (q.map f) = f (dist2 p q) := by
  simp [dist2]

theorem Line.through_map (p q : Point K) :
    (Line.through p q).map f = Line.through (p.map f) (q.map f) := by
  ext <;> simp [Line.through]

theorem Line.norm2_map (M : Line K) : (M.map f).norm2 = f M.norm2 := by
  simp [Line.norm2]

theorem Circle.through_map (o p : Point K) :
    (Circle.through o p).map f = Circle.through (o.map f) (p.map f) := by
  ext <;> simp [Circle.through, dist2_map]

theorem Circle.compass_map (o a b : Point K) :
    (Circle.compass o a b).map f = Circle.compass (o.map f) (a.map f) (b.map f) := by
  ext <;> simp [Circle.compass, dist2_map]

theorem Line.on_map_iff (M : Line K) (p : Point K) : (M.map f).On (p.map f) ↔ M.On p := by
  simp only [Line.On, Line.map_a, Line.map_b, Line.map_c, Point.map_x, Point.map_y, ← map_mul,
    ← map_add]
  exact f.injective.eq_iff

theorem Circle.on_map_iff (C : Circle K) (p : Point K) : (C.map f).On (p.map f) ↔ C.On p := by
  simp only [Circle.On, Circle.map_center, Circle.map_r2, dist2_map]
  exact f.injective.eq_iff

theorem col_map_iff (p q r : Point K) : Col (p.map f) (q.map f) (r.map f) ↔ Col p q r := by
  simp only [Col, Point.map_x, Point.map_y, ← map_sub, ← map_mul, ← map_zero f]
  exact f.injective.eq_iff

end Ink
