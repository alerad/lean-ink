import Ink.Animation.Config
import Ink.Graphics.Output

namespace Ink.Animation

/-- Fixed footer across a sequence, even during silent frames. -/
def footer {α : Type} (xs : Deferred α) (cfg : Config) : Nat :=
  if cfg.captions && xs.any (fun x => !x.1.caption.isEmpty) then 28 else 0

def svgSize (node : Xml) (fallback : Nat) : Nat × Nat :=
  let dim := fun k => ((node.attr? k).bind String.toNat?).getD fallback
  (dim "width",dim "height")

def captionSvg (node : Xml) (s : Style) (w h extra : Nat) (text : String) : Xml :=
  if extra == 0 then node else
  let t := Text.label text w extra 14
  svgFrame w (h+extra) 0 0 w (h+extra) ([node] ++ s.background 0 h w extra ++
    [Text.live {t with position := (t.position.1,t.position.2+h)} s.ink])

def captionBitmap (b : Bitmap) (s : Style) (extra : Nat) (text : String) : Bitmap :=
  if extra == 0 then b else
  let out := (Bitmap.blank b.width (b.height+extra) s.paperByte).blit b 0 0
  out.blit ((Text.label text b.width extra 14).strip s b.width extra) 0 b.height
end Ink.Animation
