import Ink.Graphics.Svg
import Ink.Graphics.Output
import Ink.Graphics.Raster

namespace Ink
instance : Drawable Icon where
  svg s i := match s.canvas with
    | none => let (w,h,_) := i.frame s.size; i.svgNode w h s.ink s.paper
    | some d => (i.svgNode d.width d.height s.ink s.paper).attr "preserveAspectRatio"
        s.aspect.svg
  bitmap := iconBitmap

@[instance_reducible] def Drawable.ofIcon {α : Type} (compile : Style → α → Icon) : Drawable α where
  svg s a := Drawable.svg s (compile s a)
  bitmap s a := Drawable.bitmap s (compile s a)
end Ink
