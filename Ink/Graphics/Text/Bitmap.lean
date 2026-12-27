import Ink.Graphics.Text.Metrics
import Ink.Graphics.Raster
namespace Ink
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


/-- A 3 × 5 face with a one-unit gutter, lifted into the same path pipeline. -/
def bitmapFont : VectorFont where
  unitsPerEm := 5
  ascent := 5
  descent := 0
  lookup c :=
    let cells := (glyph c).toList.zipIdx.flatMap fun (r,j) =>
      (List.range 3).filterMap fun i =>
        if !(r.toNat-48).testBit (2-i) then none else
        let x : Rat := i
        let y : Rat := (j : Rat)-5
        some (Contour.mk (x,y) [.line (x+1,y),.line (x+1,y+1),.line (x,y+1)] true)
    some ⟨cells,4,⟨0,-5,3,5⟩⟩

def Text.label (content : String) (w h : Nat) (size : Rat) : Text :=
  let t : Text := {content, position := (0,0), style.font.size := size}
  t.fit bundled ⟨2,1,(w : Rat)-4,(h : Rat)-2⟩

def Text.strip (t : Text) (s : Style) (w h : Nat) : Bitmap :=
  Raster.pixels w h (Raster.draw w h .id (inkGrey s.ink)
    (FloatArray.mk (Array.replicate (w*h) s.paperGrey)) t.toShapes)
end Ink
