import Ink
open Ink

/- Does converting a path preserve its outline? -/
def home : Icon := Icon.ofShapes 24 [{ contours := path% "M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z" }]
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
