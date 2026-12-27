import Ink
open Ink
namespace PageTest

def box : Shape :=
  { contours := [⟨(0,0),[.line (80,0),.line (80,60),.line (0,60)],true⟩] }

def label : Ink.Text := {content := "AV π ≤ 2",position := (2,22)}
def chart : Page String :=
  {size := ⟨96,60⟩
   elements := [.transform ⟨1,0,0,1,5,0⟩ (.clip ⟨10,30,20,20⟩
     (.interactive ⟨["a b"],"data",7⟩ (.shape box))),.text label]
   annotations := [{ref := "a b",properties := [("value","7")],declarations := [``Nat.add_comm]}]}

#draw chart
#explore chart
#animate (Animation.ofFn fun _ => chart) with {duration := 1, fps := 2}
#guard (toSvg chart).contains "<text"
#guard !(toSvg {chart with textMode := .outlines}).contains "<text"
#guard (chart.bitmap.width,chart.bitmap.height) == (96,60)
#guard chart.bitmap.get 15 31 == 0 && chart.bitmap.get 14 31 == 255 && chart.bitmap.get 35 31 == 255
#guard (List.range 25).any fun y => (List.range 96).any fun x => chart.bitmap.get x y < 128
#guard (label.measure bundled).advance < 94
#guard (label.measure bitmapFont).advance == 14*4*label.content.length/5
#guard (bundled.lookup 'π').isSome && (bundled.lookup '≤').isSome
#guard "ℕℤℚℝℂ∀∃∈∑∫∞→π≤≥".toList.all fun c => (bundled.lookup c).isSome
#guard bundled.kerning 'A' 'V' < 0
#guard (label.wrap bundled 25).length > 1
#guard ((label.truncate bundled 32).measure bundled).advance ≤ 32
#guard ((label.fit bundled ⟨0,0,28,20⟩).bounds bundled).width ≤ 28
def unit : Circle ℚ := ⟨⟨0,0⟩,1⟩
def wide : Style := {canvas := some ⟨240,120⟩}
#guard (Drawable.bitmap wide (draw unit)).width == 240
#guard (toSvg (draw unit) wide).contains "A 48 48"
#guard (toSvg (draw unit) {wide with aspect := .stretch}).contains "A 96 48"
#guard (toSvg (draw unit) {wide with aspect := .slice}).contains "A 96 96"
end PageTest

-- Reject partial path parses; check the supplied glyph boxes against all
-- endpoints and controls (lines and quadratics in the bundled face).
#eval show IO Unit from do
  for row in (include_str "../assets/fonts/dejavu/sans.txt").splitOn "\n" do
    if row.isEmpty then continue
    let [code,_,_,_,_,_,path] := row.splitOn "|" | throw <| IO.userError "bad glyph row"
    let some g := bundled.lookup (Char.ofNat (code.toNat?.getD 0)) |
      throw <| IO.userError s!"missing glyph {code}"
    unless (Svg.pathData path).2.isNone do throw <| IO.userError s!"invalid outline {code}"
    for c in g.contours do
      let controls := c.segs.flatMap fun seg => match seg with
        | .quad a _ => [a]
        | .cubic a b _ => [a,b]
        | _ => []
      for pt in c.ends ++ controls do
        unless g.bounds.contains pt do throw <| IO.userError s!"glyph bounds {code}"
