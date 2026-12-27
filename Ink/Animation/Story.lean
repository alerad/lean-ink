import Ink.Animation.Arc

namespace Ink
variable {R : Type}

namespace Animation

/-- Draw a segment up to the moving endpoint. -/
def grow (p q : Point ℚ) : Animation (Figure ℚ) :=
  (tween p q).map (Ink.segment p)

theorem sweptSupport_grow (p q : Point ℚ) :
    (grow p q).sweptSupport = (Ink.segment p q).support := by
  have seg (a b : Point ℚ) : (Ink.segment a b).support = a.lerp b '' Set.Icc 0 1 := by
    simp [Figure.support, Figure.geometry, Ink.segment, mark, Geometry.support]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun t => ?_
    change (Ink.segment p (p.lerp q t.val)).support ⊆ _
    rw [seg, seg]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u*t.val, ⟨mul_nonneg hu.1 t.property.1,
      (mul_le_of_le_one_right hu.1 t.property.2).trans hu.2⟩, by ext <;> simp [Point.lerp] <;> ring⟩
  · have finish : grow p q Time.finish = Ink.segment p q :=
      congrArg (Ink.segment p) (LawfulInterpolate.right p q)
    exact finish ▸ (grow p q).sample_support_subset Time.finish

/-- Rational quarter-turns. Each vertex is on the circle; connecting chords
approximate the arc until the exact circle replaces them at the finish. -/
def sweep (o : Point ℚ) (radius : ℚ) (steps : Nat := 64) : Animation (Figure ℚ) :=
  let atPhase := fun (s : ℚ) =>
    let t := quarterTangent (Int.fract (4*s))
    let x : ℚ := radius*(1-t^2)/(1+t^2)
    let y : ℚ := radius*2*t/(1+t^2)
    let (u,v) : ℚ × ℚ := match ⌊4*s⌋₊ % 4 with
      | 0 => (x,y)
      | 1 => (-y,x)
      | 2 => (-x,-y)
      | _ => (y,-x)
    (⟨o.x+u,o.y+v⟩ : Point ℚ)
  fun t => if t.val = 1 then circleSq o (radius^2)
    else (ofFn atPhase).trace (max 4 steps) t
end Animation

structure Storyboard.State (R : Type) where
  drawing : Figure ℚ R := 0
  caption : String := ""
  clips : Array (TimedFrame (Animation (Figure ℚ R))) := #[]

abbrev Storyboard (R : Type := Unit) (α : Type := Unit) := StateM (Storyboard.State R) α

namespace Storyboard
def showFigure (d : Figure ℚ R) : Storyboard R := modify fun s => {s with drawing := d}
def appear (d : Figure ℚ R) : Storyboard R := modify fun s => {s with drawing := s.drawing+d}
def caption (text : String) : Storyboard R := modify fun s => {s with caption := text}
def highlight [BEq R] (r : R) : Storyboard R :=
  modify fun s => {s with drawing := s.drawing.highlight [r]}

/-- Overlay a clip, retaining its last frame in subsequent clips. -/
def drawOver (seconds : ℚ) (clip : Animation (Figure ℚ R)) : Storyboard R :=
  modify fun s => {s with
    clips := s.clips.push ⟨clip.map (s.drawing + ·),seconds,s.caption⟩
    drawing := s.drawing + clip Time.finish}

def wait (seconds : ℚ) : Storyboard R := drawOver seconds (Animation.constant 0)

def timeline (story : Storyboard R) (fps : Nat) : Except String (Timeline (Figure ℚ R)) := do
  let clips := (story.run {}).2.clips
  if clips.isEmpty then throw "storyboard needs a wait or drawOver"
  let mut frames := #[]
  for clip in clips do
    let cues ← Animation.schedule {duration := clip.duration, fps, playback := .once}
    let single := cues.length == 1
    for q in cues do
      let t := if single then Time.finish else q.time
      frames := frames.push (⟨clip.value t,q.seconds,clip.caption⟩ : TimedFrame (Figure ℚ R))
  return ⟨frames⟩

instance : Animation.Source (Storyboard R) (Figure ℚ R) where
  observations story cfg := do
    Animation.Source.observations (← timeline story cfg.fps) cfg
end Storyboard
end Ink
