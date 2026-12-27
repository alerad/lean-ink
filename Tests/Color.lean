import Ink

open Ink
-- Optional: requires rsvg-convert. Keep the portable suite independent.
#eval writeColorPng "out/color.png" ((point (⟨0,0⟩ : Point ℚ)).red.label "O") {size := 128}
