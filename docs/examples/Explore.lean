import Ink.Widget
open Ink

inductive Tag where
  | guide | tip
  deriving BEq, Repr

def guide : Circle ℚ := ⟨⟨0, 0⟩, 1⟩
def p : Point ℚ := ⟨3/5, 4/5⟩

def sceneForInspection :=
  let d := ((draw guide).gray.layer "Guide").ref Tag.guide +
           (draw p).red.ref Tag.tip
  d.scene |>.describe Tag.tip "P at half time"
          |>.dependsOn Tag.tip [Tag.guide]
          |>.evidence Tag.tip ``Ink.Animation.followArc_on_circle

#explore sceneForInspection
#explore sceneForInspection.graph
