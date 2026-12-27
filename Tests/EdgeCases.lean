import Ink
open Ink

namespace EdgeCaseTests

-- 1. Odd-length dash pattern in native rasterizer: [5] on length 28 gives 3 dashes of length 5.
#guard
  let seg : Raster.Poly := ⟨#[(0, 0), (28, 0)], #[false, false], false⟩
  let pieces := Raster.dash #[5] 0 seg
  pieces.size == 3 &&
  pieces[0]!.pts == #[(0, 0), (5, 0)] &&
  pieces[1]!.pts == #[(10, 0), (15, 0)] &&
  pieces[2]!.pts == #[(20, 0), (25, 0)]

-- 2. SVG import respects geometry properties set in inline `style`.
#guard
  match Icon.parseSvg "<svg viewBox=\"0 0 20 20\"><rect style=\"width:10px;height:10px\"/></svg>" with
  | .ok imp => imp.icon.shapes.length == 1 && imp.notes.isEmpty
  | .error _ => false

-- 3. `color="currentColor"` inherits the parent's `color` instead of resetting to `.current`.
#guard
  let svg := "<svg viewBox=\"0 0 10 10\"><g color=\"red\"><rect color=\"currentColor\" fill=\"currentColor\" width=\"10\" height=\"10\"/></g></svg>"
  match Icon.parseSvg svg with
  | .ok imp =>
    match imp.icon.shapes[0]?.bind (·.fill) with
    | some paint => paint.color == .rgb 255 0 0
    | none => false
  | .error _ => false

-- 4. DOCTYPE internal subset comments containing apostrophes parse cleanly.
#guard
  let svg := "<!DOCTYPE svg [ <!-- don't break --> ]><svg viewBox=\"0 0 10 10\"><rect width=\"4\" height=\"4\"/></svg>"
  match Icon.parseSvg svg with
  | .ok imp => imp.icon.shapes.length == 1
  | .error _ => false

-- 5. `focus` with `guideMode := .hide` rejects prerequisites only supplied by hidden guides.
#guard
  let p : Plan String := .seq [
    .step { kind := .guide, duration := 1, clip := Animation.constant ((point ⟨0, 0⟩).ref "g"), refs := ["g"] },
    .group { id := "target", exports := ["t"], dependsOn := ["g"] }
      (.step { kind := .claim, duration := 1, clip := Animation.constant ((point ⟨1, 0⟩).ref "t"), refs := ["t"], dependsOn := ["g"] })
      [.step { kind := .claim, duration := 1, clip := Animation.constant ((point ⟨1, 0⟩).ref "t"), refs := ["t"], dependsOn := ["g"] }]
  ]
  match p.resolve { focus := some "target", guideMode := .hide } with
  | .error _ => true
  | .ok _ => false

-- 6. `ratToFloat` handles 400+ digit coprime numerators and denominators without `NaN`.
#guard
  let big : Nat := 10 ^ 420
  let q : Rat := ((3 * big + 1 : Int) : Rat) / (4 * big + 1 : Rat)
  let f := ratToFloat q
  let fn := ratToFloat (-q)
  q.den > big &&
  !f.isNaN && (f - 0.75).abs < 1e-12 &&
  !fn.isNaN && (fn + 0.75).abs < 1e-12

-- 7. Standard SVG/CSS named colours (`crimson`, `beige`) resolve properly instead of black/white fallback.
#guard
  Svg.color? "crimson" == some (some (.rgb 220 20 60)) &&
  Svg.color? "beige" == some (some (.rgb 245 245 220)) &&
  let g := inkGrey "crimson"
  g > 0.1 && g < 0.9

end EdgeCaseTests
