import Ink.Motion.Basic

namespace Ink
variable {α β : Type}
inductive Playback | once | loop | pingPong deriving BEq, Repr
inductive Quantization | preserveDuration | preserveObservations deriving BEq

structure ScheduleConfig where
  duration : ℚ := 4
  fps : Nat := 25
  playback : Playback := .loop

structure TimedFrame (α : Type) where
  value : α
  duration : ℚ
  caption : String := ""
structure Timeline (α : Type) where
  frames : Array (TimedFrame α)

namespace Animation
structure Cue where
  time : Time
  seconds : ℚ
  caption : String := ""

def sampleTime (p : Playback) (n i : Nat) : Time :=
  let ratio := fun (j k : Nat) => Time.clamp ((j : ℚ)/k)
  if n ≤ 1 then Time.start else match p with
  | .once => ratio i (n-1)
  | .loop => ratio i n
  | .pingPong => if i ≤ n/2 then ratio i (n/2) else ratio (n-i) (n-n/2)

def _root_.Ink.ScheduleConfig.validate (c : ScheduleConfig) : Except String Unit := do
  if c.fps = 0 then throw "fps must be positive"
  if c.duration ≤ 0 then throw "duration must be positive"

def schedule (c : ScheduleConfig) : Except String (List Cue) := do
  c.validate
  let n := max 1 ⌈c.duration*c.fps⌉₊
  return (List.range n).map fun i => ⟨sampleTime c.playback n i, c.duration/n, ""⟩

/-- A successful schedule has exactly the requested rational duration before encoding. -/
theorem schedule_spec {c : ScheduleConfig} {qs : List Cue} (h : schedule c = .ok qs) :
    qs.length = max 1 ⌈c.duration*c.fps⌉₊ ∧ qs ≠ [] ∧
    (qs.map Cue.seconds).sum = c.duration ∧ ∀ q ∈ qs, 0 < q.seconds := by
  unfold schedule ScheduleConfig.validate at h
  by_cases hf : c.fps = 0
  · rw [ite_eq_left hf] at h
    contradiction
  rw [ite_eq_right hf] at h
  by_cases hd : c.duration ≤ 0
  · rw [ite_eq_left hd] at h
    contradiction
  rw [ite_eq_right hd] at h
  apply Except.ok.inj at h
  subst qs
  let n := max 1 ⌈c.duration*c.fps⌉₊
  have hn : 0 < n := by unfold n; omega
  have hr : (n : ℚ) ≠ 0 := by positivity
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro he
    have := congrArg List.length he
    simp only [List.length_map, List.length_range, List.length_nil] at this
    exact hn.ne' this
  · simp only [List.map_map, Function.comp_def, List.map_const', List.length_range,
      List.sum_replicate, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hr
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact div_pos (lt_of_not_ge hd) (by exact_mod_cast hn)

def sample (a : Animation α) (c : ScheduleConfig) : Except String (Timeline α) := do
  return ⟨((← schedule c).map fun q => (⟨a q.time,q.seconds,q.caption⟩ : TimedFrame α)).toArray⟩

theorem Always.sample {a : Animation α} {P : α → Prop} (h : a.Always P)
    (p : Playback) (n i : Nat) : P (a (sampleTime p n i)) := h _

def forEachFrame (a : Animation α) (c : ScheduleConfig) (emit : Nat → Time → α → IO Unit) : IO Unit := do
  for (q,i) in (← IO.ofExcept (schedule c)).zipIdx do emit i q.time (a q.time)

/-- Convert cumulative time to codec ticks, rounding only at the boundary. -/
def quantize (policy : Quantization) (elapsed rate : ℚ) (count : Nat) : Nat :=
  let ticks := ⌊elapsed*rate+1/2⌋₊
  match policy with
  | .preserveObservations => max (count+1) ticks
  | .preserveDuration => max 1 ticks

abbrev Deferred (α : Type) := List (Cue × (Unit → α))
class Source (σ : Type) (α : outParam Type) where
  observations : σ → ScheduleConfig → Except String (Deferred α)
instance : Source (Time → α) α where
  observations a c := do return (← schedule c).map fun q => (q,fun _ => a q.time)
instance : Source (ℚ → α) α where
  observations a := Source.observations (ofFn a)
instance : Source (Timeline α) α where
  observations tl c := do
    c.validate
    let xs := tl.frames.toList
    if xs.isEmpty then throw "empty timeline"
    if xs.any (fun f => f.duration ≤ 0) then throw "frame durations must be positive"
    let ys := if c.playback == .pingPong then xs ++ xs.reverse.tail.dropLast else xs
    return ys.zipIdx.map fun (f,i) =>
      (⟨sampleTime .once xs.length (if i < xs.length then i else ys.length-i), f.duration,f.caption⟩, fun _ => f.value)
end Animation
end Ink
