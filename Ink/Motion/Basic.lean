import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Ink
abbrev Motion (T α : Type) := T → α
abbrev Time := Set.Icc (0 : ℚ) 1
abbrev Animation (α : Type) := Motion Time α
abbrev Easing := Time → Time

namespace Time
def start : Time := ⟨0, by simp⟩
def finish : Time := ⟨1, by simp⟩
def clamp (x : ℚ) : Time :=
  ⟨max 0 (min 1 x), le_max_left .., max_le zero_le_one (min_le_left ..)⟩
end Time

namespace Easing
def linear : Easing := id
def reverse : Easing := fun t =>
  ⟨1-t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
def easeIn : Easing := fun t => Time.clamp (t.val^2)
def easeOut : Easing := reverse ∘ easeIn ∘ reverse
def smoothstep : Easing := fun t => Time.clamp (t.val^2*(3-2*t.val))
def smootherstep : Easing := fun t => Time.clamp (t.val^3*(10+t.val*(6*t.val-15)))
def pingPong : Easing := fun t => Time.clamp (1-|2*t.val-1|)
def slice (lo hi : ℚ) : Easing := fun t => Time.clamp (lo+t.val*(hi-lo))
def delay (d : ℚ) : Easing := fun t =>
  Time.clamp (if d ≥ 1 then 0 else (t.val-max 0 d)/(1-max 0 d))
def hold (d : ℚ) : Easing := reverse ∘ delay d ∘ reverse
def repeatN (n : Nat) : Easing := fun t =>
  if n = 0 then Time.start else if t.val = 1 then Time.finish else Time.clamp (Int.fract (n*t.val))

theorem reverse_involutive : Function.Involutive reverse := by
  intro t
  exact Subtype.ext (show 1-(1-t.val) = t.val by ring)
/-- The midpoint has no rational preimage under squaring. -/
theorem easeIn_not_surjective : ¬Function.Surjective easeIn := by
  intro h
  obtain ⟨t, ht⟩ := h ⟨1/2, by norm_num⟩
  have hsq : t.val^2 = 1/2 := by
    have he := congrArg Subtype.val ht
    have hle : t.val^2 ≤ 1 := by nlinarith [t.property.1, t.property.2]
    simpa [easeIn, Time.clamp, min_eq_right hle, max_eq_right (sq_nonneg t.val)] using he
  apply irrational_sqrt_two.ne_rat (2*t.val)
  push_cast
  have hs := congrArg (fun x : ℚ => (x : ℝ)) hsq
  push_cast at hs
  have hp : 0 ≤ (t.val : ℝ) := by exact_mod_cast t.property.1
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by nlinarith)).mpr
  nlinarith
end Easing

namespace Motion
variable {T U α β : Type}
def Always (a : Motion T α) (P : α → Prop) := ∀ t, P (a t)
def swept (a : Motion T α) (meaning : α → Set β) := ⋃ t, meaning (a t)
theorem Always.precomp {a : Motion T α} {P : α → Prop} (h : Always a P) (f : U → T) :
    Always (a ∘ f) P := fun t => h (f t)
theorem swept_precomp_subset (a : Motion T α) (meaning : α → Set β) (f : U → T) :
    swept (a ∘ f) meaning ⊆ swept a meaning :=
  Set.iUnion_subset fun u => Set.subset_iUnion (fun t => meaning (a t)) (f u)
theorem swept_precomp_eq (a : Motion T α) (meaning : α → Set β) (f : U → T)
    (h : Function.Surjective f) : swept (a ∘ f) meaning = swept a meaning := by
  refine Set.Subset.antisymm (swept_precomp_subset ..) (Set.iUnion_subset fun t => ?_)
  obtain ⟨u,rfl⟩ := h t
  exact Set.subset_iUnion (fun v => meaning (a (f v))) u
end Motion

variable {α β γ K R : Type}
class Interpolate (α : Type) where
  lerp : α → α → Time → α

def tween [Interpolate α] (a b : α) : Animation α := Interpolate.lerp a b
class LawfulInterpolate (α : Type) [Interpolate α] : Prop where
  left (a b : α) : tween a b Time.start = a
  right (a b : α) : tween a b Time.finish = b

instance : Interpolate ℚ := ⟨fun a b t => a+t.val*(b-a)⟩
instance [Interpolate α] [Interpolate β] : Interpolate (α × β) :=
  ⟨fun a b t => (tween a.1 b.1 t, tween a.2 b.2 t)⟩
instance : LawfulInterpolate ℚ where
  left a b := by change a+0*(b-a)=a; ring
  right a b := by change a+1*(b-a)=b; ring
instance [Interpolate α] [Interpolate β] [LawfulInterpolate α] [LawfulInterpolate β] :
    LawfulInterpolate (α × β) where
  left a b := Prod.ext (LawfulInterpolate.left a.1 b.1) (LawfulInterpolate.left a.2 b.2)
  right a b := Prod.ext (LawfulInterpolate.right a.1 b.1) (LawfulInterpolate.right a.2 b.2)

namespace Animation
def ofFn (f : ℚ → α) : Animation α := fun t => f t.val
def constant (x : α) : Animation α := fun _ => x
def map (f : α → β) (a : Animation α) : Animation β := f ∘ a
def zipWith (f : α → β → γ) (a : Animation α) (b : Animation β) : Animation γ :=
  fun t => f (a t) (b t)
def parallel [Add α] (a b : Animation α) : Animation α := a + b
def retime (a : Animation α) (e : Easing) : Animation α := a ∘ e
def reverse (a : Animation α) := a.retime Easing.reverse
def smoothstep (a : Animation α) := a.retime Easing.smoothstep
def pingPong (a : Animation α) := a.retime Easing.pingPong
def slice (a : Animation α) (lo hi : ℚ) := a.retime (Easing.slice lo hi)
def delay (a : Animation α) (d : ℚ) := a.retime (Easing.delay d)
def hold (a : Animation α) (d : ℚ) := a.retime (Easing.hold d)
def repeatN (a : Animation α) (n : Nat) := a.retime (Easing.repeatN n)
def thenA (a b : Animation α) := ofFn fun t =>
  if t < 1/2 then a (Time.clamp (2*t)) else b (Time.clamp (2*t-1))

/-- Positive relative weights. Internal boundaries belong to the next clip. -/
def sequence (clips : List (ℚ × Animation α)) : Except String (Animation α) := do
  if clips.isEmpty || clips.any (fun c => c.1 ≤ 0) then throw "expected nonempty positive weights"
  let total := (clips.map Prod.fst).sum
  let rec atWeight (x : ℚ) : List (ℚ × Animation α) → Option α
    | [] => none
    | (w,a)::rest => if x < w || rest.isEmpty then some (a (Time.clamp (x/w)))
      else atWeight (x-w) rest
  match clips with
  | [] => throw "empty sequence"
  | (_,a)::_ => return ofFn fun t => (atWeight (t*total) clips).getD (a Time.start)

def Always (a : Animation α) (P : α → Prop) := Motion.Always a P
variable {a b : Animation α} {P : α → Prop}
theorem Always.retime (h : a.Always P) (e : Easing) : (a.retime e).Always P := Motion.Always.precomp h e
theorem Always.reverse (h : a.Always P) : a.reverse.Always P := h.retime _
theorem Always.repeatN (h : a.Always P) (n : Nat) : (a.repeatN n).Always P := fun _ => h _
theorem Always.thenA (h : a.Always P) (k : b.Always P) : (a.thenA b).Always P := by
  intro t
  simp only [Animation.thenA, ofFn]
  split
  · apply h
  · apply k
@[simp] theorem reverse_reverse (x : Animation α) : x.reverse.reverse = x := by
  funext t
  exact congrArg x (Easing.reverse_involutive t)
@[simp] theorem retime_id (x : Animation α) : x.retime id = x := rfl
theorem retime_comp (x : Animation α) (e f : Easing) :
    (x.retime e).retime f = x.retime (e ∘ f) := rfl
theorem map_retime (x : Animation α) (f : α → β) (e : Easing) :
    (x.retime e).map f = (x.map f).retime e := rfl

end Animation
end Ink
