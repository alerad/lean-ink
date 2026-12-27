import Ink.Geometry.Arc
import Ink.Graphics.Basic

namespace Ink
variable {K L M R S : Type}

inductive Geometry (K : Type) where
  | point (p : Point K)
  | line (l : Line K)
  | circle (c : Circle K)
  | arc (a : CircularArc K)
  | segment (a b : Point K)
  | ray (a b : Point K)
  | cubic (a b c d : Point K)
  deriving DecidableEq, Repr

/-- Spatial operations must transform equations as well as positions. -/
def Geometry.transform (p : Point K → Point L) (l : Line K → Line L)
    (c : Circle K → Circle L) (dir : Direction → Direction) : Geometry K → Geometry L
  | .point a => .point (p a)
  | .line a => .line (l a)
  | .circle a => .circle (c a)
  | .arc a => .arc ⟨c a.circle,p a.start,p a.finish,dir a.direction⟩
  | .segment a b => .segment (p a) (p b)
  | .ray a b => .ray (p a) (p b)
  | .cubic a b u v => .cubic (p a) (p b) (p u) (p v)

def Geometry.map (f : K → L) : Geometry K → Geometry L :=
  transform (fun p => p.map f) (fun l => l.map f) (fun c => c.map f) id

structure Mark (K R : Type) where
  geom : Geometry K
  refs : List R := []
  pen : Stroke := { width := 2, cap := .round }
  label : String := ""
  radius : ℚ := 4
  layer : String := ""
  deriving DecidableEq, Repr

@[ext] structure Figure (K : Type) (R : Type := Unit) where
  marks : List (Mark K R)
  deriving DecidableEq, Repr

def figure (ds : List (Figure K R)) : Figure K R := ⟨ds.flatMap Figure.marks⟩
def mark (g : Geometry K) : Figure K := ⟨[{geom := g}]⟩
def point (p : Point K) := mark (.point p)
def points (ps : List (Point K)) := figure (ps.map point)
protected def segment (a b : Point K) := mark (.segment a b)
def ray (a b : Point K) := mark (.ray a b)
def lineABC (a b c : K) := mark (.line ⟨a,b,c⟩)
def Figure.arc (a : CircularArc K) := mark (.arc a)
def circleSq (p : Point K) (r2 : K) := mark (.circle ⟨p,r2⟩)
def Figure.polyline (ps : List (Point K)) := figure (List.zipWith Ink.segment ps ps.tail)
def polygon (ps : List (Point K)) := Figure.polyline (ps ++ ps.take 1)
def triangle (a b c : Point K) := polygon [a,b,c]

class ToFigure (K : outParam Type) (α : Type) where
  toFigure : α → Figure K
instance : ToFigure K (Point K) := ⟨point⟩
instance : ToFigure K (CircularArc K) := ⟨Figure.arc⟩
instance : ToFigure K (Circle K) := ⟨fun c => mark (.circle c)⟩
instance : ToFigure K (Line K) := ⟨fun l => mark (.line l)⟩
instance : ToFigure K (Geometry K) := ⟨mark⟩
instance : ToFigure K (Figure K) := ⟨id⟩
def draw {α : Type} [ToFigure K α] (a : α) := ToFigure.toFigure a
def drawAll {α : Type} [ToFigure K α] (xs : List α) := figure (xs.map draw)

namespace Figure
instance : Zero (Figure K R) := ⟨⟨[]⟩⟩
instance : Add (Figure K R) := ⟨fun a b => ⟨a.marks ++ b.marks⟩⟩
instance : AddMonoid (Figure K R) where
  add_assoc a b c := congrArg Figure.mk (List.append_assoc a.marks b.marks c.marks)
  zero_add _ := rfl
  add_zero a := congrArg Figure.mk (List.append_nil a.marks)
  nsmul := nsmulRec

def mapMarks (d : Figure K R) (f : Mark K R → Mark L S) : Figure L S :=
  ⟨d.marks.map f⟩

@[simp] theorem mapMarks_id (d : Figure K R) : d.mapMarks id = d := by
  simp [mapMarks]

theorem mapMarks_comp (d : Figure K R) (f : Mark K R → Mark L S) (g : Mark L S → Mark M R) :
    (d.mapMarks f).mapMarks g = d.mapMarks (g ∘ f) := by simp [mapMarks]

@[simp] theorem mapMarks_add (a b : Figure K R) (f : Mark K R → Mark L S) :
    (a+b).mapMarks f = a.mapMarks f + b.mapMarks f := by
  change Figure.mk ((a.marks ++ b.marks).map f) = _
  rw [List.map_append]
  rfl

def transform (d : Figure K R) (f : Geometry K → Geometry L) : Figure L R :=
  d.mapMarks fun m => {m with geom := f m.geom}
def mapScalars (f : K → L) (d : Figure K R) := d.transform (Geometry.map f)
def mapRefs (f : R → S) (d : Figure K R) : Figure K S :=
  d.mapMarks fun m => {m with refs := m.refs.map f}
def refs (d : Figure K) (rs : List R) : Figure K R :=
  d.mapMarks fun m => {m with refs := rs}
def ref (d : Figure K) (r : R) := d.refs [r]
def references (d : Figure K R) := d.marks.flatMap Mark.refs
def geometry (d : Figure K R) := d.marks.map Mark.geom
def only [BEq R] (d : Figure K R) (rs : List R) : Figure K R :=
  ⟨d.marks.filter fun m => m.refs.any rs.contains⟩
def highlight [BEq R] (d : Figure K R) (rs : List R) : Figure K R :=
  d.mapMarks fun m => if m.refs.any rs.contains then
    {m with pen := {m.pen with paint := ⟨.rgb 225 65 30,1⟩, width := m.pen.width+1}}
    else m
def style (d : Figure K R) (f : Stroke → Stroke) : Figure K R :=
  d.mapMarks fun m => {m with pen := f m.pen}
@[simp] def color (d : Figure K R) (c : Color) := d.style fun s => {s with paint := {s.paint with color := c}}
@[simp] def blue (d : Figure K R) := d.color (.rgb 38 96 204)
def purple (d : Figure K R) := d.color (.rgb 135 74 178)
@[simp] def red (d : Figure K R) := d.color (.rgb 212 58 39)
def gray (d : Figure K R) := d.color (.rgb 120 128 142)
def width (d : Figure K R) (w : ℚ) := d.style fun s => {s with width := w}
@[simp] def dashed (d : Figure K R) := d.style fun s => {s with dashes := [6,5]}
def opacity (d : Figure K R) (a : ℚ) := d.style fun s => {s with paint := {s.paint with opacity := a}}
def faint (d : Figure K R) := d.opacity (1/4)
def label (d : Figure K R) (s : String) : Figure K R :=
  d.mapMarks fun m => {m with label := s}
def layer (d : Figure K R) (s : String) : Figure K R :=
  d.mapMarks fun m => {m with layer := s}
def orbit (d : Figure K R) (f : K → K) (n : Nat) :=
  figure ((List.range n).map fun i => d.mapScalars (f^[i]))

@[simp] theorem marks_add (a b : Figure K R) : (a+b).marks = a.marks ++ b.marks := rfl
@[simp] theorem map_add (a b : Figure K R) (f : K → L) :
    (a+b).mapScalars f = a.mapScalars f + b.mapScalars f := by ext; simp [mapScalars, transform, mapMarks]
theorem map_self {α : Type} {f : α → α} {l : List α} (h : ∀ x, f x = x) :
    l.map f = l := by rw [show f = id from funext h, List.map_id]
@[simp] theorem map_id (d : Figure K R) : d.mapScalars id = d := by
  apply Figure.ext
  simp only [mapScalars, transform, mapMarks]
  apply map_self
  intro m
  cases m with | mk geom => cases geom <;> rfl
theorem map_comp (d : Figure K R) (f : K → L) (g : L → M) :
    (d.mapScalars f).mapScalars g = d.mapScalars (g ∘ f) := by
  apply Figure.ext
  simp only [mapScalars, transform, mapMarks, List.map_map]
  apply List.map_congr_left
  intro m _
  cases m with | mk geom => cases geom <;> rfl
theorem map_mapRefs (d : Figure K R) (f : K → L) (g : R → S) :
    (d.mapScalars f).mapRefs g = (d.mapRefs g).mapScalars f := by
  ext; simp [mapScalars, transform, mapMarks, mapRefs, Function.comp_def]
@[simp] theorem references_map (d : Figure K R) (f : K → L) :
    (d.mapScalars f).references = d.references := by simp [references, mapScalars, transform, mapMarks, List.flatMap_map]
@[simp] theorem geometry_style (d : Figure K R) (f : Stroke → Stroke) :
    (d.style f).geometry = d.geometry := by simp [geometry, mapMarks, style, Function.comp_def]
@[simp] theorem geometry_mapRefs (d : Figure K R) (f : R → S) :
    (d.mapRefs f).geometry = d.geometry := by simp [geometry, mapMarks, mapRefs, Function.comp_def]
end Figure
@[simp] theorem draw_circle_map (c : Circle K) (f : K → L) :
    (draw c).mapScalars f = draw (c.map f) := rfl
end Ink
