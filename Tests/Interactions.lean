import Ink
open Ink Ink.Animation

namespace Interactions

def o : Point ℚ := ⟨0,0⟩
def a : Point ℚ := ⟨2,0⟩
def outer := Circle.through o a
def unit : Circle ℚ := ⟨o,1⟩
def mid (p : Point ℚ) := o.lerp p (1/2)
def path := followCircle outer a
def trail := locus mid path 32

example : (path.map mid).Always unit.On := by
  apply locus_on (c := outer)
  · intro p hp
    change dist2 o p = dist2 o a at hp
    change dist2 o (mid p) = 1
    simp [dist2, mid, Point.lerp, o, a] at *
    linear_combination hp / 4
  · exact followCircle_on_circle outer a .counterclockwise rfl

#guard (trail Time.finish).marks.length == 32

def demo : Draggable where
  initial := a
  draw p := draw outer + Ink.segment o p + point p + (point (mid p)).red
  checks p := [("On outer circle", decide (outer.On p)),
               ("Midpoint collinear", decide (Col o p (mid p)))]

#drag demo
#guard (demo.update 2520 1800).checks.map Prod.snd == #[true,true]
#guard (demo.update 2520 1801).checks.map Prod.snd == #[false,true]
#guard Draggable.widget.javascript.contains "Ink.Draggable.move"

#guard (unit.invertPoint o).isNone
#guard unit.invertPoint a == some ⟨1/2,0⟩
#guard unit.invertLine ⟨1,0,0⟩ == some (.line ⟨1,0,0⟩)
#guard unit.invertLine ⟨1,0,1⟩ == some (.circle ⟨⟨1/2,0⟩,1/4⟩)
#guard unit.invertCircle ⟨⟨1/2,0⟩,1/4⟩ == some (.line ⟨1,0,1⟩)
#guard unit.invertCircle ⟨a,1⟩ == some (.circle ⟨⟨2/3,0⟩,1/9⟩)
#guard ((draw outer).red.ref "c").invert unit == some ((circleSq o (1/4)).red.ref "c")
#guard ((Ink.segment o a).invert unit).isNone

def first := (point o).ref "A" + (point a).ref "B" + ((point o).opacity (1/2)).ref "C"
def last := (point o).ref "B" + (point ⟨4,0⟩).ref "A" + (point a).ref "D"
def halfway := morph first last (Time.clamp (1/2))
#guard halfway.geometry == [.point a,.point ⟨1,0⟩,.point o,.point a]
#guard halfway.marks.map (·.pen.paint.opacity) == [1,1,1/4,1/2]
#guard (morph (first + first) last (Time.clamp (1/2))).marks.length == 7

end Interactions
