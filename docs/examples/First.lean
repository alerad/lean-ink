import Ink.Widget
open Ink

def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩

#draw ((Ink.segment A B).blue + (draw A).red + draw B)

def upper : CircularArc ℚ :=
  ⟨⟨⟨0, 0⟩, 1⟩, A, B, .clockwise⟩

#draw (draw upper + (Ink.segment A B).dashed)

def tip := Animation.followArc upper

def viewAt (p : Point ℚ) :=
  (draw upper).gray + (Ink.segment A p).blue + (draw p).red

#draw (viewAt (tip (Time.clamp (1/2))))
#eval tip (Time.clamp (1/2))

def movie := Animation.map viewAt tip

#animate movie with { playback := .pingPong }

#guard tip (Time.clamp (1/3)) == (⟨0,1⟩ : Point ℚ)
#guard tip (Time.clamp (1/2)) == (⟨3/5,4/5⟩ : Point ℚ)
