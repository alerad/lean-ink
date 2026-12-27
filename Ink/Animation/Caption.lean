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
  let fit := if text.length * 9 > w then
    [("textLength",toString (max 1 (w-4))),("lengthAdjust","spacingAndGlyphs")] else []
  svgFrame w (h+extra) 0 0 w (h+extra) ([node] ++ s.background 0 h w extra ++
    [.elem "text" ([("x",toString (w/2)),("y",toString (h+19)),("text-anchor","middle"),
      ("font-size","14"),("font-family","sans-serif"),("fill",s.ink)] ++ fit) [.text text]])

/-- Three-bit rows, top first. Native export has no system font dependency. -/
private def glyph (c : Char) : String :=
  match c.toUpper with
  | 'A' => "25755" | 'B' => "65656" | 'C' => "34443" | 'D' => "65556"
  | 'E' => "74647" | 'F' => "74644" | 'G' => "34553" | 'H' => "55755"
  | 'I' => "72227" | 'J' => "11152" | 'K' => "55655" | 'L' => "44447"
  | 'M' => "57755" | 'N' => "57775" | 'O' => "25552" | 'P' => "65644"
  | 'Q' => "25573" | 'R' => "65655" | 'S' => "34216" | 'T' => "72222"
  | 'U' => "55557" | 'V' => "55552" | 'W' => "55775" | 'X' => "55255"
  | 'Y' => "55222" | 'Z' => "71247" | '0' => "75557" | '1' => "26227"
  | '2' => "71747" | '3' => "71217" | '4' => "55711" | '5' => "74717"
  | '6' => "34757" | '7' => "71122" | '8' => "75757" | '9' => "75711"
  | ' ' => "00000" | '.' => "00002" | ',' => "00024" | ':' => "02020"
  | '-' => "00700" | '+' => "02720" | '=' => "07070" | '/' => "11244"
  | '&' => "25257" | '!' => "22202" | '(' => "24442" | ')' => "21112"
  | '<' => "12421" | '>' => "42124" | '−' => "00700" | '×' => "05250"
  | _ => "71202"

def captionBitmap (b : Bitmap) (s : Style) (extra : Nat) (text : String) : Bitmap := Id.run do
  if extra == 0 then return b
  let shade := (inkGrey s.ink * 255).round.toUInt8
  let mut out := (Bitmap.blank b.width (b.height+extra) s.paperByte).blit b 0 0
  let k := max 1 (min 3 (b.width / (4*text.length)))
  let left := (b.width - 4*k*text.length)/2
  for (c,i) in text.toList.zipIdx do
    for (r,j) in (glyph c).toList.zipIdx do
      for x in [0:3] do
        if (r.toNat-48).testBit (2-x) then
          out := out.fillRect (left+(4*i+x)*k) (b.height+(extra-5*k)/2+j*k) k k
            shade
  return out
end Ink.Animation
