import Ink.Graphics.Write
import Ink.Core.Box

namespace Ink
inductive TextAnchor | start | middle | «end» deriving DecidableEq, Repr
inductive TextBaseline | top | middle | alphabetic | bottom deriving DecidableEq, Repr
inductive TextMode | live | outlines deriving DecidableEq, Repr
structure Font where
  family : String := "DejaVu Sans, sans-serif"
  size : Rat := 14
  weight : Nat := 400
  italic : Bool := false

structure TextStyle where
  font : Font := {}
  anchor : TextAnchor := .start
  baseline : TextBaseline := .alphabetic
  paint : Paint := {}
  letterSpacing : Rat := 0

structure Text where
  content : String
  position : Pt
  style : TextStyle := {}
  rotation : Rat := 0

structure TextMetrics where
  advance : Rat
  ascent : Rat
  descent : Rat
  bounds : Rect Rat
  deriving Repr

class TextMeasurer (F : Type) where
  measure : F → Font → String → Rat → TextMetrics

/-- A client can supply measured system font runs, including tracking. -/
structure SystemFont where
  metrics : Font → String → Rat → TextMetrics
instance : TextMeasurer SystemFont := ⟨SystemFont.metrics⟩

def Text.live (t : Text) (ink : String) : Xml :=
  let fmt := Decimal.rounded 6
  let f := t.style.font
  let x := fmt t.position.1
  let y := fmt t.position.2
  .elem "text" [("x",x),("y",y),("font-family",f.family),("font-size",fmt f.size),
    ("font-style",if f.italic then "italic" else "normal"),("font-weight",toString f.weight),
    ("letter-spacing",fmt t.style.letterSpacing),("fill",t.style.paint.color.svg ink),
    ("opacity",fmt t.style.paint.opacity),("transform",s!"rotate({fmt t.rotation} {x} {y})"),
    ("text-anchor",match t.style.anchor with | .start => "start" | .middle => "middle" | .end => "end"),
    ("dominant-baseline",match t.style.baseline with
      | .top => "text-before-edge" | .middle => "central"
      | .bottom => "text-after-edge" | .alphabetic => "alphabetic")] [.text t.content]
end Ink
