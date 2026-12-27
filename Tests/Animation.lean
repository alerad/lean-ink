import Ink

open Ink
namespace Launch

/- 1. Incidence at every rational time, independent of the frame rate. -/
def orbit (t : ℚ) : Point ℚ := ⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩
def unit : Circle ℚ := ⟨⟨0,0⟩,1⟩
theorem onOrbit (t : ℚ) : unit.On (orbit t) := by
  have h : 1+t^2 ≠ 0 := by positivity
  simp [unit,Circle.On,dist2,orbit]
  field_simp
  ring

def arcPoint := (Animation.ofFn orbit).smoothstep
example : arcPoint.Always unit.On :=
  Animation.Always.retime (a := Animation.ofFn orbit) (fun t => onOrbit t.val) _

def wheel : Animation (Figure ℚ) := arcPoint.map fun p =>
  (draw unit).gray + (Ink.segment unit.center p).blue + (point p).red.label "P"
#animate wheel with {playback := .pingPong}

/- 2. De Casteljau: the same affine steps that define cubic support. -/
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

/- 3. A captioned construction with unequal dwell times. -/
def left : Point ℚ := ⟨-3,0⟩
def right : Point ℚ := ⟨3,0⟩
def topPt : Point ℚ := ⟨0,4⟩
def bottomPt : Point ℚ := ⟨0,-4⟩
theorem bisector (p : Point ℚ) : dist2 left p = dist2 right p ↔ p.x = 0 := by
  simp only [dist2,left,right]
  constructor <;> intro h <;> nlinarith

def midpoint : Timeline (Figure ℚ) :=
  let base := Ink.segment left right + (point left).label "A" + (point right).label "B"
  let first := base + (circleSq left 25).blue
  let both := first + (circleSq right 25).purple
  let hits := both + (drawAll [topPt,bottomPt]).red
  let result := hits + (Ink.segment topPt bottomPt).red.dashed + (point ⟨0,0⟩).red.label "M"
  ⟨#[⟨base,1,"Given A and B"⟩,⟨first,1,"Radius 5 at A"⟩,⟨both,1,"Same radius at B"⟩,
     ⟨hits,3/2,"Two common points"⟩,⟨result,3,"Their line bisects AB"⟩]⟩
#animate midpoint

/- 4. Four rigid translations: the remaining area changes from 5² to 3² + 4². -/
def shift (p v : Point ℚ) : Point ℚ := ⟨p.x+v.x,p.y+v.y⟩
def twiceArea (p q r : Point ℚ) :=
  (q.x-p.x)*(r.y-p.y)-(r.x-p.x)*(q.y-p.y)
theorem rigid (p u v : Point ℚ) :
    twiceArea p (shift p u) (shift p v) = u.x*v.y-v.x*u.y := by
  simp [twiceArea,shift]
def piece (p u v : Point ℚ) := triangle p (shift p u) (shift p v)
def squares (t : ℚ) : Figure ℚ :=
  (polygon [⟨0,0⟩,⟨7,0⟩,⟨7,7⟩,⟨0,7⟩]).gray +
  (piece ⟨0,3*t⟩ ⟨3,0⟩ ⟨0,4⟩).blue +
  (piece ⟨7,0⟩ ⟨0,3⟩ ⟨-4,0⟩).purple +
  (piece ⟨7-4*t,7⟩ ⟨-3,0⟩ ⟨0,-4⟩).blue +
  (piece ⟨3*t,7-4*t⟩ ⟨0,-3⟩ ⟨4,0⟩).purple
def dissection := ((Animation.ofFn squares).smoothstep.delay (1/6)).hold (1/6)
#animate dissection with {playback := .pingPong, duration := 6}

/- 5. Pin M and scrub across the change of mark order. -/
theorem halfway (p q : Point ℚ) :
    dist2 p (p.lerp q (1/2)) = dist2 q (p.lerp q (1/2)) := by
  simp only [dist2, Point.lerp]
  ring
def graph (t : ℚ) : Scene ℚ String :=
  let p := a.lerp b t
  let q := d.lerp c t
  let m := p.lerp q (1/2)
  let ends := ((point p).blue.label "A").ref "A" + ((point q).purple.label "B").ref "B"
  let mid := ((point m).red.label "M").ref "M"
  let nodes := if t < 1/2 then ends + mid else mid + ends
  let edges := (Ink.segment p q).gray.dashed.ref "AB"
  (edges + nodes).scene.dependsOn "M" ["A","B"] |>.property "M" "x" (toString m.x)
    |>.evidence "M" ``halfway
#animate graph with {playback := .pingPong}
end Launch

/-- Run with lake env lean --run Tests/Animation.lean to publish all five. -/
def main : IO Unit := do
  let cfg : Animation.Config := {playback := .pingPong}
  writeAnimatedSvg "out/orbit.svg" Launch.wheel cfg
  writeGif "out/orbit.gif" Launch.wheel cfg
  writeGif "out/casteljau.gif" Launch.curve {cfg with duration := 6}
  writeGif "out/midpoint.gif" Launch.midpoint
  writeGif "out/dissection.gif" Launch.dissection {cfg with duration := 6}
  writeGif "out/graph.gif" Launch.graph cfg
  writeMp4 "out/casteljau.mp4" Launch.curve {cfg with duration := 6}
