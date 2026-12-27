import Ink.Animation.Story
import Ink.Figure.Scene

namespace Ink
variable {R : Type}

/-- Role of a step in a structured animation plan. -/
inductive StepKind
  | given
  | guide
  | construction
  | witness
  | claim
  deriving DecidableEq, BEq, Repr

/-- One atomic animation step carrying optional scene metadata and theorem links. -/
structure Step (R : Type := Unit) where
  kind : StepKind
  duration : ℚ := 1
  clip : Animation (Figure ℚ R)
  caption : String := ""
  refs : List R := []
  dependsOn : List R := []
  declarations : List Lean.Name := []

/-- Metadata for a collapsible group (e.g. a reusable theorem-backed construction). -/
structure GroupMeta (R : Type := Unit) where
  id : String
  kind : StepKind := .construction
  title : String := ""
  exports : List R := []
  dependsOn : List R := []
  declarations : List Lean.Name := []

/-- Hierarchical animation AST supporting multi-scope expansion and guide retirement. -/
inductive Plan (R : Type := Unit) where
  | empty
  | step (s : Step R)
  | seq (items : List (Plan R))
  | group (info : GroupMeta R) (compact : Plan R) (detailed : List (Plan R))

/-- Optional proof-carrying wrapper in `Type 0`.
Certifies `Spec` in Lean; does not certify visual or renderer fidelity. -/
structure Prefab (R : Type := Unit) (Spec : Prop) where
  decl : Lean.Name
  proof : Spec
  plan : Plan R

/-- Policy for `.guide` steps inside an expanded group. -/
inductive GuideMode
  | retireFade (seconds : ℚ := 1/4)
  | keepFaded (opacity : ℚ := 1/4)
  | hide
  deriving DecidableEq, BEq, Repr

/-- Multi-scope rewrite policy applied to an immutable `Plan`. -/
structure Scope where
  defaultDepth : Nat := 0
  overrides : List (String × Nat) := []
  focus : Option String := none
  guideMode : GuideMode := .retireFade (1/4)
  deriving DecidableEq, BEq, Repr

namespace Scope
def overview : Scope := { defaultDepth := 0, guideMode := .hide }
def guided : Scope := { defaultDepth := 1, guideMode := .retireFade (1/4) }
def full : Scope := { defaultDepth := 64, guideMode := .retireFade (1/4) }
def expand (id : String) (depth : Nat := 1) : Scope :=
  { defaultDepth := 0, overrides := [(id, depth)] }
def focusOn (id : String) (depth : Nat := 1) : Scope :=
  { defaultDepth := 0, overrides := [(id, depth)], focus := some id }
end Scope

namespace Plan

/-- Convenience smart constructor for a group whose compact form reveals a static figure. -/
def revealGroup (info : GroupMeta R) (summary : Figure ℚ R) (detailed : List (Plan R))
    (duration : ℚ := 1) : Plan R :=
  .group info
    (.step {
      kind := info.kind
      duration := duration
      clip := Animation.reveal summary
      caption := info.title
      refs := info.exports
      dependsOn := info.dependsOn
      declarations := info.declarations
    })
    detailed

/-- Collect all group instance IDs in traversal order. -/
def groupIds : Plan R → List String
  | .empty => []
  | .step _ => []
  | .seq items => items.flatMap groupIds
  | .group info compact detailed => info.id :: (compact.groupIds ++ detailed.flatMap groupIds)

/-- Check whether a group with `id` occurs in the plan. -/
def hasGroup (id : String) (p : Plan R) : Bool :=
  p.groupIds.contains id

private def hasDup : List String → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Check that all leaf durations are strictly positive. -/
def checkDurations : Plan R → Except String Unit
  | .empty => .ok ()
  | .step s =>
    if s.duration ≤ 0 then .error s!"step duration must be positive (caption: '{s.caption}')"
    else .ok ()
  | .seq items => do
    for item in items do checkDurations item
  | .group _ compact detailed => do
    checkDurations compact
    for item in detailed do checkDurations item

/-- Validate unique group IDs and positive durations. -/
def validate (p : Plan R) : Except String Unit := do
  if hasDup p.groupIds then
    throw "plan contains duplicate group id"
  p.checkDurations

/-- Presentation-only transform: fade all `.guide` steps to `opacity`. -/
def fadeGuides (opacity : ℚ := 1/4) : Plan R → Plan R
  | .empty => .empty
  | .step s =>
    if s.kind == .guide then
      .step { s with clip := s.clip.map (·.opacity opacity) }
    else .step s
  | .seq items => .seq (items.map (fadeGuides opacity))
  | .group info compact detailed =>
    .group info (compact.fadeGuides opacity) (detailed.map (fadeGuides opacity))

/-- Destructive projection: omit all steps of `kind`. -/
def dropKind (kind : StepKind) : Plan R → Plan R
  | .empty => .empty
  | .step s => if s.kind == kind then .empty else .step s
  | .seq items => .seq (items.map (dropKind kind))
  | .group info compact detailed =>
    .group info (compact.dropKind kind) (detailed.map (dropKind kind))

private def attachMeta (info : GroupMeta R) : Plan R → Plan R
  | .empty => .empty
  | .step s => .step {
      s with
      refs := if s.refs.isEmpty then info.exports else s.refs
      dependsOn := s.dependsOn ++ info.dependsOn
      declarations := s.declarations ++ info.declarations
    }
  | .seq items => .seq (items.map (attachMeta info))
  | .group m c d => .group m c d

private def lookupOverride (overrides : List (String × Nat)) (id : String) : Option Nat :=
  (overrides.find? fun (k, _) => k == id).map Prod.snd

private def selectDepth (overrides : List (String × Nat)) : Nat → Plan R → Plan R
  | _, .empty => .empty
  | _, .step s => .step s
  | d, .seq items => .seq (items.map (selectDepth overrides d))
  | d, .group info compact detailed =>
    let eff := (lookupOverride overrides info.id).getD d
    if eff == 0 then
      attachMeta info (selectDepth overrides 0 compact)
    else
      .group info compact (detailed.map (selectDepth overrides (eff - 1)))

private def planRefs : Plan R → List R
  | .empty => []
  | .step s => s.refs
  | .seq items => items.flatMap planRefs
  | .group info compact detailed =>
    info.exports ++ compact.planRefs ++ detailed.flatMap planRefs

private def planDeps : Plan R → List R
  | .empty => []
  | .step s => s.dependsOn
  | .seq items => items.flatMap planDeps
  | .group info compact detailed =>
    info.dependsOn ++ compact.planDeps ++ detailed.flatMap planDeps

private def planEdges : Plan R → List (R × R)
  | .empty => []
  | .step s => s.refs.flatMap fun r => s.dependsOn.map (r, ·)
  | .seq items => items.flatMap planEdges
  | .group info compact detailed =>
    let gEdges := info.exports.flatMap fun r => info.dependsOn.map (r, ·)
    gEdges ++ compact.planEdges ++ detailed.flatMap planEdges

private def refClosure [BEq R] (edges : List (R × R)) (seeds : List R) : List R :=
  let stepOnce (seen : List R) : List R :=
    let next := seen.flatMap fun r =>
      edges.filterMap fun (a, b) => if a == r then some b else none
    (seen ++ next).eraseDups
  (List.range (edges.length + 1)).foldl (fun acc _ => stepOnce acc) seeds.eraseDups

private def findGroup (target : String) : Plan R → Option (Plan R)
  | .empty => none
  | .step _ => none
  | .seq items =>
    items.foldl (fun acc item => acc.orElse fun _ => findGroup target item) none
  | g@(.group info compact detailed) =>
    if info.id == target then some g
    else
      (findGroup target compact).orElse fun _ =>
        detailed.foldl (fun acc item => acc.orElse fun _ => findGroup target item) none

private def prefixBefore (target : String) : Plan R → Bool × List (Plan R)
  | .empty => (false, [])
  | p@(.step _) => (false, [p])
  | .seq items =>
    items.foldl (fun (found, acc) item =>
      if found then (true, acc)
      else
        let (f, ps) := prefixBefore target item
        (f, acc ++ ps)) (false, [])
  | g@(.group info compact detailed) =>
    if info.id == target then (true, [])
    else
      let (fc, pc) := prefixBefore target compact
      if fc then (true, pc)
      else
        let (fd, pd) := detailed.foldl (fun (found, acc) item =>
          if found then (true, acc)
          else
            let (f, ps) := prefixBefore target item
            (f, acc ++ ps)) (false, [])
        if fd then (true, pd) else (false, [g])

private def mutePlan : Plan R → Plan R
  | .empty => .empty
  | .step s => .step { s with clip := Animation.constant ((s.clip Time.finish).faint), duration := 1/4 }
  | .seq items => .seq (items.map mutePlan)
  | .group info compact _ => attachMeta info (mutePlan compact)

/-- Fixed-order pure scope rewrite pipeline:
validate → focus/excerpt → dependency closure → depth/override branch selection → guide visibility. -/
def applyScope [BEq R] (sc : Scope) (p : Plan R) : Except String (Plan R) := do
  p.validate
  match sc.guideMode with
  | .retireFade sec => if sec ≤ 0 then throw "guide fade duration must be positive"
  | _ => pure ()
  let rewritten ← match sc.focus with
    | none => pure (selectDepth sc.overrides sc.defaultDepth p)
    | some target =>
      match findGroup target p with
      | none => throw s!"unknown focus group: {target}"
      | some g =>
        let edges := p.planEdges
        let needed := refClosure edges (g.planDeps ++ g.planRefs)
        let (_, pre) := prefixBefore target p
        let prereqs := pre.filter fun item =>
          item.planRefs.any needed.contains
        let setup := prereqs.map fun item => mutePlan (selectDepth [] 0 item)
        let targetDepth := (lookupOverride sc.overrides target).getD 1
        let focused := selectDepth sc.overrides targetDepth g
        pure (.seq (setup ++ [focused]))
  let styled := match sc.guideMode with
    | .hide => rewritten.dropKind .guide
    | .keepFaded op => rewritten.fadeGuides op
    | .retireFade _ => rewritten
  return styled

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
    Plan R → StateM (LowerState R) (Figure ℚ R)
  | .empty => pure 0
  | .step s => do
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
    let sceneAnim : Animation (Scene ℚ R) := s.clip.map fun f => mkScene st (base + f)
    modify fun st => { st with clips := st.clips.push ⟨sceneAnim, s.duration, s.caption⟩ }
    if s.kind == .guide then
      pure (s.clip Time.finish)
    else
      modify fun st => { st with persistent := st.persistent + s.clip Time.finish }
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
          let d := if t.val = 1 then base else base + localGuides.opacity (1 - t.val)
          mkScene st d
        modify fun st => { st with clips := st.clips.push ⟨fadeAnim, sec, ""⟩ }
        pure 0
      | .keepFaded op =>
        modify fun st => { st with persistent := st.persistent + localGuides.opacity op }
        pure 0
      | .hide => pure 0
    else
      pure 0

private def runLower (p : Plan R) (mode : GuideMode := .retireFade (1/4)) :
    Except String (LowerState R) := do
  p.validate
  match mode with
  | .retireFade sec => if sec ≤ 0 then throw "guide fade duration must be positive"
  | _ => pure ()
  let (_, st) := (lowerRec mode 0 p).run {}
  if st.clips.isEmpty then throw "plan has no executable steps"
  return st

/-- Lower a `Plan` to a `Timeline (Scene ℚ R)` carrying declarations and dependency edges. -/
def toSceneTimeline (p : Plan R) (fps : Nat) (mode : GuideMode := .retireFade (1/4)) :
    Except String (Timeline (Scene ℚ R)) := do
  let st ← runLower p mode
  let mut frames := #[]
  for clip in st.clips do
    let cues ← Animation.schedule { duration := clip.duration, fps, playback := .once }
    let single := cues.length == 1
    for q in cues do
      let t := if single then Time.finish else q.time
      frames := frames.push (⟨clip.value t, q.seconds, clip.caption⟩ : TimedFrame (Scene ℚ R))
  return ⟨frames⟩

/-- Lower a `Plan` to a plain `Storyboard R` for `Figure`-only callers. -/
def toStoryboard (p : Plan R) (mode : GuideMode := .retireFade (1/4)) :
    Except String (Storyboard R) := do
  let st ← runLower p mode
  return do
    for clip in st.clips do
      Storyboard.caption clip.caption
      Storyboard.showFigure 0
      Storyboard.drawOver clip.duration (clip.value.map Scene.drawing)

/-- Final persistent figure produced by lowering `p` (with retired guides removed). -/
def finalDrawing (p : Plan R) (mode : GuideMode := .retireFade (1/4)) :
    Except String (Figure ℚ R) := do
  let st ← runLower p mode
  return st.persistent

/-- Exact rational total duration of the lowered plan. -/
def totalDuration (p : Plan R) (mode : GuideMode := .retireFade (1/4)) :
    Except String ℚ := do
  let st ← runLower p mode
  return (st.clips.toList.map TimedFrame.duration).sum

instance : Animation.Source (Plan R) (Scene ℚ R) where
  observations p cfg := do
    Animation.Source.observations (← p.toSceneTimeline cfg.fps) cfg

/-- Fading a guide figure preserves its mathematical centerline support
(note: `Figure.support` ignores opacity, including 0). -/
theorem fadeGuides_step_support (s : Step R) (op : ℚ) (t : Time) :
    ((s.clip t).opacity op).support = (s.clip t).support := by
  simp [Figure.opacity]

end Plan
end Ink
