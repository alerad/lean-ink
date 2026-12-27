import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Ink.Motion.Basic

namespace Ink
abbrev RealTime := Set.Icc (0 : ℝ) 1
abbrev RealAnimation (α : Type) := Motion RealTime α
noncomputable def Time.toReal (t : Time) : RealTime :=
  ⟨t.val, ⟨by exact_mod_cast t.property.1, by exact_mod_cast t.property.2⟩⟩

namespace RealAnimation
variable {α β : Type}
noncomputable section

def restrict (a : RealAnimation α) : Animation α := a ∘ Time.toReal

def easing (f : ℝ → ℝ) (t : RealTime) : RealTime :=
  ⟨max 0 (min 1 (f t.val)), le_max_left .., max_le zero_le_one (min_le_left ..)⟩
def easeIn := easing (fun t => t^2)
def smoothstep := easing (fun t => t^2*(3-2*t))

theorem swept_retime (a : RealAnimation α) (meaning : α → Set β) (f : ℝ → ℝ)
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    Motion.swept (a ∘ easing f) meaning = Motion.swept a meaning := by
  apply Motion.swept_precomp_eq
  intro y
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show y.val ∈ Set.Icc (f 0) (f 1) by rw [h0,h1]; exact y.property)
  exact ⟨⟨x,hx⟩, Subtype.ext (by simp [easing, he, min_eq_right y.property.2,
    max_eq_right y.property.1])⟩

theorem swept_easeIn (a : RealAnimation α) (m : α → Set β) :
    Motion.swept (a ∘ easeIn) m = Motion.swept a m :=
  swept_retime a m _ (by fun_prop) (by norm_num) (by norm_num)
theorem swept_smoothstep (a : RealAnimation α) (m : α → Set β) :
    Motion.swept (a ∘ smoothstep) m = Motion.swept a m :=
  swept_retime a m _ (by fun_prop) (by norm_num) (by norm_num)

theorem easeIn_sample (t : Time) : Time.toReal (Easing.easeIn t) = easeIn (Time.toReal t) := by
  apply Subtype.ext
  simp [Time.toReal, Easing.easeIn, Time.clamp, easeIn, easing]
theorem smoothstep_sample (t : Time) : Time.toReal (Easing.smoothstep t) = smoothstep (Time.toReal t) := by
  apply Subtype.ext
  simp [Time.toReal, Easing.smoothstep, Time.clamp, smoothstep, easing]
end
end RealAnimation
end Ink
