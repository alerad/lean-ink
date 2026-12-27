import Ink.Graphics.Base
import Ink.Graphics.Parse

namespace Ink

/-- The grey level of a colour, `0` black and `1` white (Rec. 709 luma of the sRGB values). -/
def Color.grey (ink : Float) : Color → Float
  | .current => ink
  | .rgb r g b => (0.2126 * r.toFloat + 0.7152 * g.toFloat + 0.0722 * b.toFloat) / 255

/-- Native grayscale uses the same CSS subset as SVG import. -/
def inkGrey (ink : String) : Float :=
  ((Svg.color? ink).join.getD .current).grey 0

def Style.paperGrey (s : Style) : Float :=
  ((s.paper.bind Svg.color?).join.getD (.rgb 255 255 255)).grey (inkGrey s.ink)

def Style.paperByte (s : Style) := (s.paperGrey * 255).round.toUInt8
end Ink
