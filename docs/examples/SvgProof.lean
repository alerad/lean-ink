import Ink
open Ink

/- Does converting a path preserve its outline? -/
-- Original stepped gable and diamond attic window, mirrored about x = 12.
def home : Icon := Icon.ofShapes 24 [{ contours := path%
  "M12 2 L22 10 L19 10 L19 22 L14 22 L14 15 L10 15 L10 22 L5 22 L5 10 L2 10 Z M12 6 L10 9 L12 12 L14 9 Z" }]
#draw home
def outlineTerm := home.toTerm?.getD .empty
-- Check conversion succeeded before reasoning about the defaulted value.
theorem converted : home.toTerm? = some outlineTerm := by decide +kernel
example : outlineTerm.support = home.canvas.toAff '' home.outline :=
  Icon.support_toTerm converted
example : outlineTerm.drawsSame (.map (Affine2.reflectVertical (1/2)) outlineTerm) = true :=
  by decide +kernel

-- Run with lake env lean --run docs/examples/SvgProof.lean
def main : IO Unit :=
  writePng "docs/assets/home.png" home {size := 144}
