import Ink.Graphics
open Ink

#guard Decimal.exact? (1/3) == none
#guard Decimal.rounded 3 (-2/3) == "-0.667"
#guard Decimal.rounded 0 (3/2) == "2"
#guard ((Decimal.exact? (1/(2:Rat)^90)).bind Decimal.parse?) == some (1/(2:Rat)^90)
#guard Decimal.parse? "1e900000" == none
#guard (Affine2.ofSvgMatrix 1 2 3 4 5 6).apply (7,8) == (36,52)
#guard (Affine2.ofXform (.matrix 1 2 3 4 5 6)).apply (7,8) == (36,52)
#guard ((Affine2.ofXform (.skewX 45)).apply (0,1)).1 > 0.99

private def art : Icon := Icon.ofShapes 1 [{contours := [⟨(1/3,0),[.line (1,1)],false⟩]}]
private def faded : Icon := Icon.ofShapes 1 [{contours := [],fill := some {opacity := 1/3}}]
private def skew : Icon := Icon.ofShapes 1 [{contours := [],xf := [.matrix 1 (1/3) 0 1 0 0]}]
private def fails {α : Type} : Except String α → Bool
  | .error _ => true
  | _ => false
#guard fails faded.toSvgExact && fails skew.toSvgExact
#guard !(faded.toSvgText.contains "1/3") && !(skew.toSvgText.contains "1/3")
#guard !fails art.toSvgExact
#guard (Icon.ofSvg! art.toSvgText) == art.scale 3
#guard match faded.exportSvg (.rounded 3) with
  | .ok s => s.contains "0.333"
  | _ => false
private def compact : Icon := svg% "<svg viewBox='-2 -1 4 4'><path d='M.5.5 1e-3-2a1 1 0 011 1'/></svg>"
example : compact.shapes.length = 1 := by decide +kernel
#guard (Icon.ofSvg! compact.toSvgText) == compact

private def styled := Icon.ofSvg! "\uFEFF<svg viewBox='0 0 10 10'><g opacity='.5'>
  <rect width='1' height='1' opacity='.5' transform='translate(5 5)'
    style='opacity:.2;opacity:.5;transform:translate(1 1)'/></g></svg>"
#guard match styled.shapes with
  | [s] => s.fill.map (·.opacity) == some (1/4) && s.xf == [.matrix 1 0 0 1 1 1]
  | _ => false

private def pathIcon (d : String) := Icon.ofSvg!
  ("<svg viewBox='0 0 10 10'><path stroke='black' stroke-linecap='round' d='" ++ d ++ "'/></svg>")
#guard (pathIcon "M5 5").shapes.isEmpty
#guard (Drawable.bitmap {size := 50} (pathIcon "M5 5Z")).data.data.any (· < 128)
#guard match Icon.parseSvg "<svg viewBox='0 0 10 10'><defs><g id='a'><use href='#a'/>
  <use href='#a'/><circle r='1'/></g></defs><use href='#a'/><use href='#a'/></svg>" with
  | .ok r => r.icon.shapes.length == 2 && r.notes.any (·.contains "cyclic")
  | _ => false
-- Exercise the same global budget with a small limit.
#guard match Xml.parse "<svg><g><rect width='1' height='1'/></g><g><rect width='1' height='1'/></g></svg>" with
  | .ok x =>
    let (shapes,c) := (Svg.walk [] 0 {} x).run {ids := [], remaining := 4}
    shapes.size == 1 && c.notes.any (·.contains "budget")
  | _ => false
