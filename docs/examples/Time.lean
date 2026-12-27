import Ink
open Ink

/- Does a new clock change the set visited? -/
open Ink.Animation
private def dotQ : Animation (Figure ℚ) := fun t => point ⟨t.val,t.val⟩
private noncomputable def dotR : RealAnimation (Figure ℝ) := fun t => point ⟨t.val,t.val⟩

example : (dotQ.retime Easing.smoothstep).sweptRealSupport ⊆ Motion.swept dotR Figure.support := by
  rw [← RealAnimation.swept_smoothstep dotR Figure.support]
  apply sweptRealSupport_subset
  intro t
  change dotR (Time.toReal (Easing.smoothstep t)) = _
  rw [RealAnimation.smoothstep_sample]
  rfl


def track := (dotQ.retime Easing.smoothstep).map fun p =>
  (Ink.segment ⟨0,0⟩ ⟨1,1⟩).gray + p.red
#animate track with { playback := .pingPong }

-- Run with lake env lean --run docs/examples/Time.lean
def main : IO Unit :=
  writeGif "docs/assets/track.gif" track { playback := .pingPong, duration := 3, fps := 25, style := { size := 260 } }
