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

inductive Depth
  | limited (n : Nat)
  | unlimited
  deriving DecidableEq, BEq, Repr

def Depth.next : Depth → Depth
  | .unlimited => .unlimited
  | .limited n => .limited (n-1)

/-- Multi-scope rewrite policy applied to an immutable `Plan`. -/
structure Scope where
  defaultDepth : Depth := .limited 0
  overrides : List (String × Nat) := []
  focus : Option String := none
  guideMode : GuideMode := .retireFade (1/4)
  deriving DecidableEq, BEq, Repr

namespace Scope
def overview : Scope := { defaultDepth := .limited 0, guideMode := .hide }
def guided : Scope := { defaultDepth := .limited 1, guideMode := .retireFade (1/4) }
def full : Scope := { defaultDepth := .unlimited, guideMode := .retireFade (1/4) }
def expand (id : String) (depth : Nat := 1) : Scope :=
  { defaultDepth := .limited 0, overrides := [(id, depth)] }
def focusOn (id : String) (depth : Nat := 1) : Scope :=
  { defaultDepth := .limited 0, overrides := [(id, depth)], focus := some id }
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

def hasDup : List String → Bool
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

end Plan

/-- Exactly one selected branch, retaining the group's metadata and guide boundary. -/
inductive Selected (R : Type) where
  | step (s : Step R)
  | seq (items : List (Selected R))
  | group (info : GroupMeta R) (expanded : Bool) (items : List (Selected R))

structure ResolvedPlan (R : Type) where
  tree : Selected R
  guideMode : GuideMode

end Ink
