import Ink.Widget
open Ink

inductive Tag where
  | guide | tip
  deriving BEq, Repr

def guide : Circle ℚ := ⟨⟨0, 0⟩, 1⟩
def p : Point ℚ := ⟨3/5, 4/5⟩

theorem tip_on_guide : guide.On p := by
  norm_num [guide, p, Circle.On, dist2]

def sceneForInspection :=
  let d := ((draw guide).gray.layer "Guide").ref Tag.guide +
           (draw p).red.ref Tag.tip
  d.scene |>.describe Tag.tip "P = (3/5, 4/5) lies on the guide"
          |>.dependsOn Tag.tip [Tag.guide]
          |>.evidence Tag.tip ``tip_on_guide

#explore sceneForInspection
#explore sceneForInspection.graph
