import Ink
open Ink Ink.Animation

private def times (p : Playback) (n : Nat) :=
  (List.range n).map fun i => (sampleTime p n i).val
#guard times .once 1 == [0]
#guard times .once 3 == [0,1/2,1]
#guard times .loop 4 == [0,1/4,1/2,3/4]
#guard times .pingPong 4 == [0,1/2,1,1/2]
#guard times .pingPong 5 == [0,1/2,1,2/3,1/3]

private def invalid {α : Type} : Except String α → Bool
  | .error _ => true
  | _ => false
#guard invalid (schedule {fps := 0})
#guard invalid (schedule {duration := -1})
#guard invalid (Source.observations (⟨#[]⟩ : Timeline Nat) {})
#guard invalid (Source.observations (⟨#[⟨1,0,""⟩]⟩ : Timeline Nat) {})

private def slide := tween (⟨0,0⟩ : Point ℚ) ⟨2,0⟩
private def positions (camera : CameraPolicy) : List Pt :=
  match prepare slide {duration := 1, fps := 3, playback := .once, camera} with
  | .error _ => []
  | .ok xs => xs.flatMap fun (_,s) => (Camera.compile s 100).items.map (·.anchor)
#guard positions .shared == [(10,50),(50,50),(90,50)]
#guard positions .perFrame == [(50,50),(50,50),(50,50)]
#guard positions (.fixed ((0,-1),(2,1))) == [(0,50),(50,50),(100,50)]

open Storyboard in
def construction : Storyboard := do
  caption "Baseline"
  drawOver 1 (grow ⟨-1,0⟩ ⟨1,0⟩)
  caption "Circle"
  drawOver 2 (sweep ⟨0,0⟩ 1)
  wait 1

#guard match construction.timeline 4 with
  | .ok tl => tl.frames.size == 16 &&
      tl.frames.back?.map (fun f => f.value.geometry) ==
        some [.segment ⟨-1,0⟩ ⟨1,0⟩, .circle ⟨⟨0,0⟩,1⟩]
  | .error _ => false
#animate construction with {fps := 8, playback := .once}

#guard quantize .preserveDuration (1/100) 25 1 == 1
#guard quantize .preserveObservations (1/100) 25 1 == 2
#guard invalid (prepare slide {style := {size := 0}})
#print axioms Ink.Animation.schedule_spec
#print axioms Ink.Animation.sweptSupport_drawCubic
#print axioms Ink.Easing.easeIn_not_surjective

-- The executable frames and the real-time specification agree on the rational grid.
private def dotQ : Animation (Figure ℚ) := fun t => point ⟨t.val,t.val⟩
private noncomputable def dotR : RealAnimation (Figure ℝ) := fun t => point ⟨t.val,t.val⟩

example : (dotQ.retime Easing.smoothstep).sweptRealSupport ⊆ Motion.swept dotR Figure.support := by
  rw [← RealAnimation.swept_smoothstep dotR Figure.support]
  apply sweptRealSupport_subset
  intro t
  change dotR (Time.toReal (Easing.smoothstep t)) = _
  rw [RealAnimation.smoothstep_sample]
  rfl

#guard positions .auto == positions .shared
#guard match prepare (constant ((point (⟨0,0⟩ : Point ℚ)).bound 2)) {duration := 1, fps := 1} with
  | .ok [(_,s)] => s.bounds == some ((-2,-2),(2,2)) && s.zoom == 1
  | _ => false
#guard match prepare (constant ((point (⟨0,0⟩ : Point ℚ)).zoom 3)) {duration := 1, fps := 1} with
  | .ok [(_,s)] => s.zoom == 3
  | _ => false
