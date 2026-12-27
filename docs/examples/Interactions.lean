import Ink
open Ink

def origin : Point ℚ := ⟨0,0⟩
def rim : Circle ℚ := ⟨origin,4⟩
def midpointOfRadius (p : Point ℚ) := origin.lerp p (1/2)
def moving := Animation.followCircle rim ⟨2,0⟩
def diagram (p : Point ℚ) :=
  draw rim + Ink.segment origin p + point p + (point (midpointOfRadius p)).red
def sweep : Animation (Figure ℚ) :=
  let trace := locus midpointOfRadius moving 64
  fun t => diagram (moving t) + (trace t).red
#animate sweep

def free : Draggable where
  initial := ⟨2,0⟩
  draw := diagram
  checks p := [("On circle", decide (rim.On p)),
               ("Collinear", decide (Col origin p (midpointOfRadius p)))]
#drag free


def invCircle : Circle ℚ := ⟨⟨0,0⟩,4⟩
def inverted : Animation (Figure ℚ) := fun t =>
  let source := lineABC (1 : ℚ) 0 (1+t.val)
  draw invCircle + source + ((source.invert invCircle).getD 0).red
#animate inverted

def before := (point (⟨-2,0⟩ : Point ℚ)).ref "P" + (draw invCircle).ref "rim"
def after := (point (⟨2,1⟩ : Point ℚ)).ref "P"
#animate morph before after

-- Replay a horizontal drag through the rim, using the widget’s drawing function.
def replay : Animation (Scene ℚ Unit) := fun t =>
  let p : Point ℚ := ⟨2 - 4*t.val, 0⟩
  let d := free.draw p + (point p).blue.label "P" + (point (midpointOfRadius p)).red.label "M"
  d.window ⟨-3,-3⟩ ⟨3,3⟩

def main : IO Unit := do
  let cfg : Animation.Config := {duration := 3, fps := 16, playback := .pingPong, style.size := 280}
  writeGif "docs/assets/drag.gif" replay cfg
  writeGif "docs/assets/inversion.gif" inverted cfg
  writeGif "docs/assets/morph.gif" (morph before after) cfg
