import Ink.Page.Basic
namespace Ink
variable {R : Type}

private def fmt := Decimal.rounded 4
partial def Element.svg (s : Style) (ids : R → String) (mode : TextMode) (font : VectorFont)
    (el : Element R) : Xml :=
  let go := Element.svg s ids mode font
  match el with
  | .shape a => a.svgNode fmt s.ink
  | .text t => match mode with
    | .live => t.live s.ink
    | .outlines => .elem "g" [("aria-label",t.content)] ((t.toShapes font).map (·.svgNode fmt s.ink))
  | .group xs => .elem "g" [] (xs.map go)
  | .transform m e => .elem "g" [("transform",Xform.attr fmt [.matrix m.a m.c m.b m.d m.e m.f])] [go e]
  | .interactive md e => md.decorate ids (go e)
  | .title name e => .elem "g" [] [.elem "title" [] [.text name],go e]
  | .clip b e =>
    if b.width ≤ 0 ∨ b.height ≤ 0 then .elem "g" [] [] else
    .elem "svg" [("x",fmt b.x),("y",fmt b.y),("width",fmt b.width),("height",fmt b.height),
      ("overflow","hidden"),("viewBox",s!"{fmt b.x} {fmt b.y} {fmt b.width} {fmt b.height}")] [go e]

def Page.svg (p : Page R) (s : Style := {}) (ids : R → String := fun _ => "") : Xml :=
  let d := s.canvas.getD p.size
  let w := p.size.width
  let h := p.size.height
  (svgFrame d.width d.height 0 0 w h (s.background 0 0 w h ++
    p.elements.map (Element.svg s ids p.textMode p.font))).attr "preserveAspectRatio" s.aspect.svg
end Ink
