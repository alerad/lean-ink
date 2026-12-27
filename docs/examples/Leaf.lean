import Ink
open Ink

/- Can a symmetric drawing remember which half came first? -/
open DihedralGroup
def edge : Term := .cubic ⟨(1/2, 1/8), (1, 3/8), (3/4, 5/8), (1/2, 7/8)⟩
def leaf : Term := .mirrorCopy (sr 0) edge

#draw leaf

example : leaf.undo = some (edge, Term.act (sr 0) edge) := rfl
example : Point.toProd '' leaf.toFigure.realSupport = leaf.support :=
  Term.realSupport_toFigure leaf
#draw ({cols := 2, items := [("Edge", edge), ("Leaf", leaf)]} : Sheet Term)

-- Run with lake env lean --run docs/examples/Leaf.lean
def main : IO Unit :=
  writeSvg "docs/assets/leaf.svg" ({cols := 2, items := [("Edge", edge), ("Leaf", leaf)]} : Sheet Term)
