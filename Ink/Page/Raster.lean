import Ink.Page.Svg
import Ink.Graphics
namespace Ink
open Raster
variable {R : Type}

partial def Element.draw (w h : Nat) (ink : Float) (font : VectorFont) (view : Affine2 Float)
    (img : FloatArray) (el : Element R) : FloatArray := Id.run do
  let go := Element.draw w h ink font view
  match el with
  | .shape a => return Raster.draw w h view ink img [a]
  | .text t => return Raster.draw w h view ink img (t.toShapes font)
  | .group xs => return xs.foldl go img
  | .transform m e => return Element.draw w h ink font (view.comp (m.map ratToFloat)) img e
  | .interactive _ e | .title _ e => return go img e
  | .clip b e =>
    if b.width ≤ 0 ∨ b.height ≤ 0 then return img
    let corners := #[(b.x,b.y),(b.right,b.y),(b.right,b.bottom),(b.x,b.bottom)].map ptF
    let mask := coverage w h (polyEdges view #[corners]) .nonzero
    let painted := go img e
    let mut out := img
    for i in [:w*h] do
      out := out.set! i (out[i]! + mask[i]! * (painted[i]!-out[i]!))
    return out

def Page.bitmap (p : Page R) (s : Style := {}) : Bitmap :=
  let ⟨w,h⟩ := s.canvas.getD p.size
  let view := (Viewport.mk p.size.rect ⟨0,0,w,h⟩ s.aspect).down
  pixels w h (p.elements.foldl (Element.draw w h (inkGrey s.ink) p.font (view.map ratToFloat))
    (FloatArray.mk (Array.replicate (w*h) s.paperGrey)))

instance : Drawable (Page R) where
  svg s p := p.svg s
  bitmap s p := p.bitmap s
end Ink
