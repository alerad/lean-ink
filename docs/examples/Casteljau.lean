import Ink
open Ink

/- Why does the last interpolation land on the cubic? -/
def a : Point ℚ := ⟨-3,-1⟩
def b : Point ℚ := ⟨-2,3⟩
def c : Point ℚ := ⟨1,-3⟩
def d : Point ℚ := ⟨3,1⟩
def controls := Ink.Cubic.mk a b c d
def casteljau := controls.evalWith Point.lerp

theorem onCurve (t : Ink.Time) :
    casteljau t.val ∈ (Geometry.cubic a b c d).support := ⟨t.val,t.property,rfl⟩

def curve (t : ℚ) : Figure ℚ :=
  let u := a.lerp b t
  let v := b.lerp c t
  let w := c.lerp d t
  let x := u.lerp v t
  let y := v.lerp w t
  let p := casteljau t
  ((Figure.polyline [a,b,c,d]).dashed + drawAll [a,b,c,d]).gray.layer "Controls" +
  (mark (.cubic a b c d)).gray.faint +
  (Figure.polyline [u,v,w] + drawAll [u,v,w]).blue.layer "First" +
  (Ink.segment x y + drawAll [x,y]).purple.layer "Second" +
  ((Animation.drawCubic controls (Time.clamp t)).width 3 + (point p).label "P").red
#animate curve with {duration := 6, playback := .pingPong}

-- Run with lake env lean --run docs/examples/Casteljau.lean
def main : IO Unit :=
  writeGif "docs/assets/casteljau.gif" curve { duration := 6, playback := .pingPong, style := { size := 320 } }
