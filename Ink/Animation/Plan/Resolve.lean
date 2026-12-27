import Ink.Animation.Plan.Basic

namespace Ink
variable {R : Type}

def GuideMode.validate : GuideMode → Except String Unit
  | .retireFade sec => do
    if sec ≤ 0 then throw "guide fade duration must be positive"
  | .keepFaded op => do
    if op < 0 || op > 1 then throw "guide opacity must be in [0,1]"
  | .hide => pure ()

namespace Plan

/-- Descendant requests force the path to their branch. Explicit ancestor
overrides take precedence; unreachable requests are rejected after selection. -/
def choice (sc : Scope) (d : Depth) (id : String) (compact : Plan R)
    (details : List (Plan R)) : Depth :=
  match sc.overrides.lookup id with
  | some n => .limited n
  | none =>
    let targets := sc.focus.toList ++ sc.overrides.map Prod.fst
    if targets.isEmpty then d
    else if targets.any compact.hasGroup then .limited 0
    else if d == .limited 0 && targets.any (details.flatMap groupIds).contains then .limited 1
    else d

def select (sc : Scope) (d : Depth) : Plan R → Selected R
  | .empty => .seq []
  | .step s => .step s
  | .seq xs => .seq (xs.map (select sc d))
  | .group m c xs =>
    let depth := choice sc d m.id c xs
    if depth == .limited 0 then .group m false [select sc depth.next c]
    else .group m true (xs.map (select sc depth.next))

def executable : Plan R → Bool
  | .empty => false
  | .step _ => true
  | .seq xs => (xs.map executable).any id
  | .group _ c xs => c.executable && (xs.map executable).any id

def checkBranches : Plan R → Except String Unit
  | .empty | .step _ => pure ()
  | .seq xs => do for x in xs do checkBranches x
  | .group m c xs => do
    if !c.executable || !(xs.map executable).any id then throw s!"empty branch: {m.id}"
    checkBranches c
    for x in xs do checkBranches x
end Plan

namespace Selected

def ids : Selected R → List String
  | .step _ => []
  | .seq xs => xs.flatMap ids
  | .group m _ xs => m.id :: xs.flatMap ids

/-- Actual mark references plus explicit dependency handles. -/
def provides (s : Step R) := s.refs ++ (s.clip Time.finish).references

def steps : Selected R → List (Step R)
  | .step s => [s]
  | .seq xs => xs.flatMap steps
  | .group m _ xs => (xs.flatMap steps).map fun s =>
      {s with dependsOn := m.dependsOn ++ s.dependsOn,
              declarations := m.declarations ++ s.declarations}

/-- Optional strict lint. External inputs must be supplied explicitly. -/
def lint [BEq R] (p : Selected R) (external : List R := []) : Except String Unit := do
  let mut seen := external
  for s in p.steps do
    if !s.dependsOn.all seen.contains then throw s!"missing or forward dependency: {s.caption}"
    seen := provides s ++ seen
  let rec check : Selected R → Except String Unit
    | .step _ => pure ()
    | .seq xs => do for x in xs do check x
    | .group m _ xs => do
      let produced := (xs.flatMap steps).filter (·.kind != .guide)
      let refs := produced.flatMap fun s => (s.clip Time.finish).references
      if !m.exports.all refs.contains then throw s!"missing exported geometry: {m.id}"
      for x in xs do check x
  check p

/-- Prefix of *selected* producers, target subtree and enclosing prerequisites. -/
private def locate (id : String) :
    Selected R → List (Step R) × Option (Selected R × List R)
  | .step s => ([s], none)
  | .seq xs => scan (xs.map (locate id))
  | .group m b xs =>
    if m.id == id then ([], some (.group m b xs, []))
    else
      let (prior, hit) := scan (xs.map (locate id))
      (prior.map (fun s => {s with dependsOn := m.dependsOn ++ s.dependsOn,
                                   declarations := m.declarations ++ s.declarations}),
       hit.map fun (g, deps) => (g, m.dependsOn ++ deps))
where
  scan (xs : List (List (Step R) × Option (Selected R × List R))) := Id.run do
    let mut prior := []
    for (ss, hit) in xs do
      prior := prior ++ ss
      if hit.isSome then return (prior, hit)
    return (prior, none)

/-- Reverse dependency slice in execution order. Keep all contributing steps
for a multi-mark handle, never reselect a producer's compact alternative. -/
def focus [BEq R] (id : String) (p : Selected R) (external : List R := [])
    (hideGuides : Bool := false) : Except String (Selected R) := do
  let (prior, some (target, deps)) := locate id p | throw s!"unreachable focus: {id}"
  let mut needed := deps
  let mut internal := []
  for s in target.steps do
    if !(hideGuides && s.kind == .guide) then
      needed := needed ++ s.dependsOn.filter (!internal.contains ·)
      internal := provides s ++ internal
  let mut setup := []
  for s in prior.reverse do
    if !(hideGuides && s.kind == .guide) && (provides s).any needed.contains then
      needed := needed ++ s.dependsOn
      let still := (s.clip Time.finish).faint
      setup := Selected.step {s with clip := Animation.constant still, duration := 1/4} :: setup
  let mut seen := external
  for item in setup do
    for s in item.steps do
      if !s.dependsOn.all seen.contains then throw s!"missing or forward prerequisite: {s.caption}"
      seen := provides s ++ seen
  if !needed.all seen.contains then
    throw s!"missing prerequisite for {id}: expand its producer or declare an external input"
  return .seq (setup ++ [target])
end Selected

def Plan.checkScope (sc : Scope) (p : Plan R) (tree : Selected R) : Except String Unit := do
  p.validate
  p.checkBranches
  sc.guideMode.validate
  let ids := sc.overrides.map Prod.fst
  if hasDup ids then throw "duplicate group override"
  for id in sc.focus.toList ++ ids do
    if !p.hasGroup id then throw s!"unknown group: {id}"
    if !tree.ids.contains id then throw s!"conflicting branch requests: {id}"

def Plan.resolve [BEq R] (sc : Scope) (p : Plan R) (external : List R := []) : Except String (ResolvedPlan R) :=
  let tree := p.select sc sc.defaultDepth
  match p.checkScope sc tree with
  | .error e => .error e
  | .ok _ => match sc.focus with
    | none => .ok ⟨tree, sc.guideMode⟩
    | some id => do return ⟨← tree.focus id external (sc.guideMode == .hide), sc.guideMode⟩

abbrev Plan.applyScope [BEq R] (sc : Scope) (p : Plan R) := p.resolve sc
end Ink
