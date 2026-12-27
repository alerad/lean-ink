import Ink
open Ink

inductive Vertex | a | b | p | q deriving DecidableEq
instance : Repr Vertex where
  reprPrec v _ := match v with | .a => "a" | .b => "b" | .p => "p" | .q => "q"
inductive Tag | guide | tip deriving BEq, Repr

namespace GenDocsAssets

-- Getting started (docs/getting-started.md & docs/recipes.md)
def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩
def upper : CircularArc ℚ := ⟨⟨⟨0, 0⟩, 1⟩, A, B, .clockwise⟩
def tip := Animation.followArc upper
def viewAt (p : Point ℚ) : Figure ℚ :=
  (draw upper).gray + (Ink.segment A p).blue + (draw p).red
def movie := Animation.map viewAt tip

-- Figures (docs/figures.md)
def fA : Point ℚ := ⟨-3, 0⟩
def fB : Point ℚ := ⟨3, 0⟩
def fP : Point ℚ := ⟨0, 4⟩
def fQ : Point ℚ := ⟨0, -4⟩
def fC := Circle.through fA fP
def fD := Circle.through fB fP

theorem fUpper : fC.On fP ∧ fD.On fP :=
  ⟨Circle.on_through fA fP, Circle.on_through fB fP⟩

def lens : Figure ℚ := figure [
  (draw fC).blue, (draw fD).purple,
  (Ink.segment fA fB).gray.dashed, (Ink.segment fP fQ).red,
  (point fP).red.label "P", (point fQ).red.label "Q"]

def named : Figure ℚ Vertex := figure [
  (point fA).ref .a, (point fB).ref .b, (point fP).ref .p, (point fQ).ref .q,
  (Ink.segment fA fP).refs [.a, .p], (Ink.segment fB fP).refs [.b, .p]]

def lensScene := named.scene
  |>.describe .p "Upper intersection"
  |>.dependsOn .p [.a, .b]
  |>.dependsOn .q [.a, .b]
  |>.evidence .p ``fUpper

-- Animation (docs/animation.md)
def travel := tween (⟨-2, 0⟩ : Point ℚ) ⟨2, 0⟩
def slider := travel.smoothstep.map fun p => (point p).red.label "P"

def exampleArc : CircularArc ℚ :=
  ⟨⟨⟨0, 0⟩, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, .counterclockwise⟩
def compassStroke :=
  Animation.sweepArc exampleArc + (Animation.followArc exampleArc).map (fun p => (point p).red)

-- Recipes (docs/recipes.md)
def rGuide : Circle ℚ := ⟨⟨0, 0⟩, 1⟩
def rP : Point ℚ := ⟨3/5, 4/5⟩

theorem tip_on_guide : rGuide.On rP := by
  norm_num [rGuide, rP, Circle.On, dist2]

def sceneForInspection :=
  let d := ((draw rGuide).gray.layer "Guide").ref Tag.guide +
           (draw rP).red.ref Tag.tip
  d.scene |>.describe Tag.tip "P = (3/5, 4/5) lies on the guide"
          |>.dependsOn Tag.tip [Tag.guide]
          |>.evidence Tag.tip ``tip_on_guide

end GenDocsAssets

open GenDocsAssets in
def main : IO Unit := do
  -- Getting started
  writeSvg "docs/assets/first-step1.svg"
    ((Ink.segment A B).blue + (draw A).red + draw B) { size := 220 }
  writeSvg "docs/assets/first-step2.svg"
    (draw upper + (Ink.segment A B).dashed) { size := 220 }
  writeSvg "docs/assets/first-step3.svg"
    (viewAt (tip (Time.clamp (1/2)))) { size := 240 }
  writeGif "docs/assets/first-movie.gif" movie
    { duration := 4, fps := 25, playback := .pingPong, style := { size := 260 } }

  -- Figures
  writeSvg "docs/assets/lens.svg" lens { size := 300 }
  writeSvg "docs/assets/lens-scene.svg" (lensScene.beside lensScene.graph).linked { size := 300 }

  -- Animation
  writeGif "docs/assets/slider.gif" slider
    { duration := 3, fps := 25, playback := .pingPong, style := { size := 260 } }
  writeGif "docs/assets/compass-arc.gif" compassStroke
    { duration := 3, fps := 25, playback := .once, style := { size := 260 } }

  -- Recipes
  writeSvg "docs/assets/explore-scene.svg"
    (sceneForInspection.beside sceneForInspection.graph).linked { size := 260 }
  writeSvg "docs/assets/stages.svg"
    (stages [("Start", viewAt A), ("Finish", viewAt B)]) { size := 240 }
