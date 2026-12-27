import Ink.Widget
open Ink

def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩
def upper : CircularArc ℚ :=
  ⟨⟨⟨0, 0⟩, 1⟩, A, B, .clockwise⟩

def tip := Animation.followArc upper

def frameAt (p : Point ℚ) : Figure ℚ :=
  (draw upper).gray + (Ink.segment A B).gray +
  (Ink.segment A p).blue + (Ink.segment p B).blue + (draw p).red

#animate (Animation.map frameAt tip) with { playback := .pingPong }

theorem arms_perpendicular (t : Time) :
    ((tip t).x + 1) * ((tip t).x - 1) + (tip t).y ^ 2 = 0 := by
  have valid : upper.Valid := by
    norm_num [CircularArc.Valid, Circle.On, dist2, upper, A, B]
  have h : upper.circle.On (tip t) :=
    Animation.followArc_on_circle upper valid t
  simp only [Circle.On, dist2, upper, sub_zero] at h
  linear_combination h

def easedTip := Animation.retime tip Easing.easeIn

#animate (Animation.map frameAt easedTip) with { playback := .pingPong }

example (t : Time) :
    ((easedTip t).x + 1) * ((easedTip t).x - 1) + (easedTip t).y ^ 2 = 0 :=
  arms_perpendicular (Easing.easeIn t)

-- Generate the README preview from the very same function.
def main : IO Unit :=
  writeGif "docs/assets/diameter.gif" (Animation.map frameAt tip)
    { playback := .pingPong, duration := 4, fps := 25, style := { size := 320 } }

-- The diagram really uses the point in the theorem, independently of style.
theorem frame_geometry (p : Point ℚ) :
    (frameAt p).geometry =
      [.arc upper, .segment A B, .segment A p, .segment p B, .point p] := rfl
