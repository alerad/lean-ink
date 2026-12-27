import Ink
open Ink

namespace PlanTests

def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩
def C : Point ℚ := ⟨1, 2⟩

def P₁ : Point ℚ := ⟨0, 3/4⟩
def Q₁ : Point ℚ := ⟨0, -3/4⟩
def M₁ : Point ℚ := ⟨0, 0⟩

def P₂ : Point ℚ := ⟨1/4, 1⟩
def Q₂ : Point ℚ := ⟨7/4, 1⟩
def M₂ : Point ℚ := ⟨1, 1⟩

theorem perp_bisector_mem :
    dist2 A P₁ = (5/4)^2 ∧ dist2 B P₁ = (5/4)^2 ∧
    dist2 A Q₁ = (5/4)^2 ∧ dist2 B Q₁ = (5/4)^2 ∧
    dist2 A M₁ = dist2 B M₁ := by
  norm_num [dist2, A, B, P₁, Q₁, M₁]

theorem perp_bisector_BC_mem :
    dist2 B P₂ = (5/4)^2 ∧ dist2 C P₂ = (5/4)^2 ∧
    dist2 B Q₂ = (5/4)^2 ∧ dist2 C Q₂ = (5/4)^2 ∧
    dist2 B M₂ = dist2 C M₂ := by
  norm_num [dist2, B, C, P₂, Q₂, M₂]

/-- Reusable perpendicular-bisector plan prefab with compact & detailed views. -/
def perpBisectorPlan (id : String) (u v p q mid : Point ℚ)
    (uRef vRef outRef : String) (thm : Lean.Name) : Plan String :=
  let bisector := (Ink.segment p q).red.dashed.ref outRef
  let midPt := (point mid).red.ref outRef
  let compactFig := bisector + midPt
  .group
    { id := id
      kind := .construction
      title := s!"Bisect {uRef}{vRef}"
      exports := [outRef]
      dependsOn := [uRef, vRef]
      declarations := [thm] }
    (.step {
      kind := .construction
      duration := 1
      clip := Animation.reveal compactFig
      caption := s!"Bisector of {uRef}{vRef}"
      refs := [outRef]
      dependsOn := [uRef, vRef]
      declarations := [thm]
    })
    [ .step {
        kind := .guide
        duration := 1
        clip := (Animation.sweep u (5/4) 24).map fun d => d.blue.faint.ref s!"{id}_c1"
        caption := s!"Circle at {uRef}"
      }
    , .step {
        kind := .guide
        duration := 1
        clip := (Animation.sweep v (5/4) 24).map fun d => d.purple.faint.ref s!"{id}_c2"
        caption := s!"Circle at {vRef}"
      }
    , .step {
        kind := .construction
        duration := 1
        clip := (Animation.grow p q).map fun d => d.red.dashed.ref outRef
        caption := s!"Join intersections for {id}"
        refs := [outRef]
        dependsOn := [uRef, vRef]
      }
    , .step {
        kind := .claim
        duration := 1/2
        clip := Animation.constant midPt
        caption := s!"Midpoint of {uRef}{vRef}"
        refs := [outRef]
        dependsOn := [uRef, vRef]
        declarations := [thm]
      }
    ]

def bisectABPrefab : Prefab String (dist2 A M₁ = dist2 B M₁) :=
  { decl := ``perp_bisector_mem
    proof := perp_bisector_mem.2.2.2.2
    plan := perpBisectorPlan "bisect_AB" A B P₁ Q₁ M₁ "A" "B" "bisAB" ``perp_bisector_mem }

def twoBisectorsPlan : Plan String :=
  .seq [
    .step {
      kind := .given
      duration := 1/2
      clip := Animation.constant ((Ink.segment A B).ref "A" + (point A).ref "A" + (point B).ref "B")
      caption := "Given A, B"
      refs := ["A", "B"]
    },
    .step {
      kind := .given
      duration := 1/2
      clip := Animation.constant ((Ink.segment B C).ref "C" + (point C).ref "C")
      caption := "Given C"
      refs := ["C"]
      dependsOn := ["B"]
    },
    bisectABPrefab.plan,
    perpBisectorPlan "bisect_BC" B C P₂ Q₂ M₂ "B" "C" "bisBC" ``perp_bisector_BC_mem
  ]

-- 1. End-of-plan retirement: expanded group as the entire plan leaves zero guide marks on last frame.
#guard
  match bisectABPrefab.plan.applyScope Scope.guided with
  | .error _ => false
  | .ok rewritten =>
    match rewritten.toSceneTimeline 10 (.retireFade (1/4)), rewritten.finalDrawing (.retireFade (1/4)) with
    | .ok tl, .ok final =>
      match tl.frames.back? with
      | some last => last.value.drawing.geometry == final.geometry &&
                     !(last.value.drawing.references.contains "bisect_AB_c1") &&
                     !(last.value.drawing.references.contains "bisect_AB_c2")
      | none => false
    | _, _ => false

-- 2. Nested group ownership: inner group retires only inner guides; outer group retires outer guides.
def nestedPlan : Plan String :=
  .group { id := "outer", exports := ["out"] }
    (.step { kind := .claim, duration := 1, clip := Animation.constant ((point M₁).ref "out"), refs := ["out"] })
    [ .step { kind := .guide, duration := 1, clip := Animation.constant ((point A).ref "g_outer") }
    , .group { id := "inner", exports := ["in"] }
        (.step { kind := .claim, duration := 1, clip := Animation.constant ((point M₂).ref "in"), refs := ["in"] })
        [ .step { kind := .guide, duration := 1, clip := Animation.constant ((point B).ref "g_inner") }
        , .step { kind := .claim, duration := 1, clip := Animation.constant ((point M₂).ref "in"), refs := ["in"] }
        ]
    , .step { kind := .claim, duration := 1, clip := Animation.constant ((point M₁).ref "out"), refs := ["out"] }
    ]

#guard
  match nestedPlan.applyScope Scope.full with
  | .error _ => false
  | .ok rewritten =>
    match rewritten.toSceneTimeline 4 (.retireFade (1/4)) with
    | .ok tl =>
      -- During the outer claim (after inner retired, before outer retired), g_outer is still visible
      -- and g_inner is gone; at the final frame, both guides are gone.
      let hasOuterBeforeEnd := tl.frames.any fun f =>
        f.value.drawing.references.contains "g_outer" &&
        !(f.value.drawing.references.contains "g_inner") &&
        f.value.drawing.references.contains "in"
      match tl.frames.back? with
      | some last =>
        hasOuterBeforeEnd &&
        !(last.value.drawing.references.contains "g_outer") &&
        !(last.value.drawing.references.contains "g_inner")
      | none => false
    | .error _ => false

-- 3. Multi-instance toggling & validation errors (duplicate id, unknown focus, non-positive duration).
#guard
  let dup : Plan String := .seq [bisectABPrefab.plan, bisectABPrefab.plan]
  match dup.applyScope Scope.overview with
  | .error _ => true
  | .ok _ => false

#guard
  match twoBisectorsPlan.applyScope (Scope.focusOn "does_not_exist") with
  | .error _ => true
  | .ok _ => false

#guard
  let badDur : Plan String := .step { kind := .given, duration := 0, clip := Animation.constant 0 }
  match badDur.applyScope Scope.overview with
  | .error _ => true
  | .ok _ => false

-- 4. LOD Scope Invariance & metadata propagation across overview, oneBisection, and full.
#guard
  let ov := twoBisectorsPlan.applyScope Scope.overview
  let one := twoBisectorsPlan.applyScope (Scope.expand "bisect_AB")
  let full := twoBisectorsPlan.applyScope Scope.full
  match ov, one, full with
  | .ok pOv, .ok pOne, .ok pFull =>
    match pOv.finalDrawing .hide, pOne.finalDrawing (.retireFade (1/4)), pFull.finalDrawing (.retireFade (1/4)),
          pOv.totalDuration .hide, pOne.totalDuration (.retireFade (1/4)), pFull.totalDuration (.retireFade (1/4)),
          pOne.toSceneTimeline 8 (.retireFade (1/4)) with
    | .ok fOv, .ok fOne, .ok fFull, .ok dOv, .ok dOne, .ok dFull, .ok tlOne =>
      let declsOk := match tlOne.frames.back? with
        | some last => last.value.declarations.any fun (_, n) => n == ``perp_bisector_mem
        | none => false
      fOv.geometry == fOne.geometry &&
      fOne.geometry == fFull.geometry &&
      dOv == 3 && dOne == (11/2 + 1/4) && dFull == (8 + 1/2) &&
      declsOk
    | _, _, _, _, _, _, _ => false
  | _, _, _ => false

-- 5. Excerpt focus mode: focuses on bisect_AB with prerequisite A, B and drops bisect_BC.
#guard
  match twoBisectorsPlan.applyScope (Scope.focusOn "bisect_AB") with
  | .error _ => false
  | .ok pFoc =>
    match pFoc.finalDrawing (.retireFade (1/4)) with
    | .ok f =>
      f.references.contains "A" &&
      f.references.contains "bisAB" &&
      !(f.references.contains "bisBC")
    | .error _ => false

end PlanTests
