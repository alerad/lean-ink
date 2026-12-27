import Ink.Animation.Plan.Resolve

namespace Ink
variable {R : Type}

structure CompiledPlan (R : Type) where
  finalDrawing : Figure ℚ R
  clips : Array (TimedFrame (Animation (Scene ℚ R)))

private structure LowerState (R : Type) where
  persistent : Figure ℚ R := 0
  edges : List (R × R) := []
  declarations : List (R × Lean.Name) := []
  properties : List (R × String × String) := []
  clips : Array (TimedFrame (Animation (Scene ℚ R))) := #[]

private def mkScene (st : LowerState R) (d : Figure ℚ R) : Scene ℚ R :=
  { drawing := d
    observer := inferInstance
    edges := st.edges
    declarations := st.declarations
    properties := st.properties }

private def lowerRec (mode : GuideMode) (outerGuides : Figure ℚ R) :
    Selected R → StateM (LowerState R) (Figure ℚ R)
  | .step s => do
    if s.kind == .guide && mode == .hide then return 0
    let clip : Animation (Figure ℚ R) := match s.kind, mode with
      | .guide, .keepFaded op => s.clip.map (·.opacity op)
      | _, _ => s.clip
    modify fun st =>
      let newEdges := s.refs.flatMap fun r => s.dependsOn.map (r, ·)
      let newDecls := s.refs.flatMap fun r => s.declarations.map (r, ·)
      let newProps := if s.caption.isEmpty then [] else s.refs.map fun r => (r, "Step", s.caption)
      { st with
        edges := st.edges ++ newEdges
        declarations := st.declarations ++ newDecls
        properties := st.properties ++ newProps }
    let st ← get
    let base := st.persistent + outerGuides
    let sceneAnim : Animation (Scene ℚ R) := clip.map fun f => mkScene st (base + f)
    modify fun st => { st with clips := st.clips.push ⟨sceneAnim, s.duration, s.caption⟩ }
    if s.kind == .guide && !(mode matches .keepFaded _) then
      pure (s.clip Time.finish)
    else
      modify fun st => { st with persistent := st.persistent + clip Time.finish }
      pure 0
  | .seq items => do
    let mut localGuides : Figure ℚ R := 0
    for item in items do
      let g ← lowerRec mode (outerGuides + localGuides) item
      localGuides := localGuides + g
    pure localGuides
  | .group info _ detailed => do
    modify fun st =>
      let newEdges := info.exports.flatMap fun r => info.dependsOn.map (r, ·)
      let newDecls := info.exports.flatMap fun r => info.declarations.map (r, ·)
      let newProps := if info.title.isEmpty then [] else info.exports.map fun r => (r, "Group", info.title)
      { st with
        edges := st.edges ++ newEdges
        declarations := st.declarations ++ newDecls
        properties := st.properties ++ newProps }
    let mut localGuides : Figure ℚ R := 0
    for item in detailed do
      let g ← lowerRec mode (outerGuides + localGuides) item
      localGuides := localGuides + g
    if !localGuides.marks.isEmpty then
      match mode with
      | .retireFade sec =>
        let st ← get
        let base := st.persistent + outerGuides
        let fadeAnim : Animation (Scene ℚ R) := fun t =>
          let d := if t.val = 1 then base else base + localGuides.style (fun pen =>
            {pen with paint := {pen.paint with opacity := pen.paint.opacity * (1 - t.val)}})
          mkScene st d
        modify fun st => { st with clips := st.clips.push ⟨fadeAnim, sec, ""⟩ }
        pure 0
      | .keepFaded _ | .hide => pure 0
    else
      pure 0

/-- The implicit root retires its guides exactly like a nested group. -/
def ResolvedPlan.compile (p : ResolvedPlan R) : Except String (CompiledPlan R) := do
  p.guideMode.validate
  let root := Selected.group { id := "" } true [p.tree]
  let (_, st) := (lowerRec p.guideMode 0 root).run {}
  if st.clips.isEmpty then throw "plan has no visible steps"
  if st.clips.any (·.duration ≤ 0) then throw "nonpositive clip duration"
  return ⟨st.persistent, st.clips⟩

def Plan.compile [BEq R] (p : Plan R) (sc := Scope.full) (external : List R := []) : Except String (CompiledPlan R) := do
  (← p.resolve sc external).compile

namespace CompiledPlan
def totalDuration (p : CompiledPlan R) := (p.clips.toList.map TimedFrame.duration).sum

def toSceneTimeline (st : CompiledPlan R) (fps : Nat) : Except String (Timeline (Scene ℚ R)) := do
  let mut frames := #[]
  for clip in st.clips do
    let cues ← Animation.schedule { duration := clip.duration, fps, playback := .once }
    let single := cues.length == 1
    for q in cues do
      let t := if single then Time.finish else q.time
      frames := frames.push (⟨clip.value t, q.seconds, clip.caption⟩ : TimedFrame (Scene ℚ R))
  return ⟨frames⟩

def toStoryboard (st : CompiledPlan R) : Storyboard R := do
  for clip in st.clips do
    Storyboard.caption clip.caption
    Storyboard.showFigure 0
    Storyboard.drawOver clip.duration (clip.value.map Scene.drawing)

instance : Animation.Source (CompiledPlan R) (Scene ℚ R) where
  observations p cfg := do
    Animation.Source.observations (← p.toSceneTimeline cfg.fps) cfg
end CompiledPlan

instance : Animation.Source (ResolvedPlan R) (Scene ℚ R) where
  observations p cfg := do Animation.Source.observations (← p.compile) cfg

instance [BEq R] : Animation.Source (Plan R) (Scene ℚ R) where
  observations p cfg := do Animation.Source.observations (← p.compile) cfg

end Ink
