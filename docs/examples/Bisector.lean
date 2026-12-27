import Ink
open Ink

/- Which points are equally far from the two centers? -/
def left : Point ℚ := ⟨-3,0⟩
def right : Point ℚ := ⟨3,0⟩
def topPt : Point ℚ := ⟨0,4⟩
def bottomPt : Point ℚ := ⟨0,-4⟩
theorem bisector (p : Point ℚ) : dist2 left p = dist2 right p ↔ p.x = 0 := by
  simp only [dist2,left,right]
  constructor <;> intro h <;> nlinarith

def bisectorSteps : Timeline (Figure ℚ) :=
  let base := Ink.segment left right + (point left).label "A" + (point right).label "B"
  let first := base + (circleSq left 25).blue
  let both := first + (circleSq right 25).purple
  let hits := both + (drawAll [topPt,bottomPt]).red
  let result := hits + (Ink.segment topPt bottomPt).red.dashed + (point ⟨0,0⟩).red.label "M"
  ⟨#[⟨base,1,"Given A and B"⟩,⟨first,1,"Radius 5 at A"⟩,⟨both,1,"Same radius at B"⟩,
     ⟨hits,3/2,"Two common points"⟩,⟨result,3,"Their line bisects AB"⟩]⟩
#animate bisectorSteps


example : dist2 left topPt = dist2 right topPt := (bisector topPt).mpr rfl
example : dist2 left bottomPt = dist2 right bottomPt := (bisector bottomPt).mpr rfl

-- Run with lake env lean --run docs/examples/Bisector.lean
def main : IO Unit :=
  writeGif "docs/assets/bisector.gif" bisectorSteps { style := { size := 320 }, playback := .loop }
