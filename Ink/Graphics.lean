import Ink.Graphics.Svg
import Ink.Graphics.Output
import Ink.Graphics.Raster

namespace Ink
instance : Drawable Icon where
  svg s i := let (w, h, _) := i.frame s.size; i.svgNode w h s.ink s.paper
  bitmap := iconBitmap

@[instance_reducible] def Drawable.ofIcon {α : Type} (compile : Style → α → Icon) : Drawable α where
  svg s a := Drawable.svg s (compile s a)
  bitmap s a := Drawable.bitmap s (compile s a)
end Ink
