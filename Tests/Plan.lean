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
  match bisectABPrefab.plan.compile Scope.guided with
  | .error _ => false
  | .ok rewritten =>
    match rewritten.toSceneTimeline 10 with
    | .ok tl =>
      match tl.frames.back? with
      | some last => last.value.drawing.geometry == rewritten.finalDrawing.geometry &&
                     !(last.value.drawing.references.contains "bisect_AB_c1") &&
                     !(last.value.drawing.references.contains "bisect_AB_c2")
      | none => false
    | _ => false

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
  match nestedPlan.compile Scope.full with
  | .error _ => false
  | .ok rewritten =>
    match rewritten.toSceneTimeline 4 with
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
  match dup.compile Scope.overview with
  | .error _ => true
  | .ok _ => false

#guard
  match twoBisectorsPlan.compile (Scope.focusOn "does_not_exist") with
  | .error _ => true
  | .ok _ => false

#guard
  let badDur : Plan String := .step { kind := .given, duration := 0, clip := Animation.constant 0 }
  match badDur.compile Scope.overview with
  | .error _ => true
  | .ok _ => false

-- 4. LOD Scope Invariance & metadata propagation across overview, oneBisection, and full.
#guard
  let ov := twoBisectorsPlan.compile Scope.overview
  let one := twoBisectorsPlan.compile (Scope.expand "bisect_AB")
  let full := twoBisectorsPlan.compile Scope.full
  match ov, one, full with
  | .ok pOv, .ok pOne, .ok pFull =>
    let (fOv, fOne, fFull) := (pOv.finalDrawing, pOne.finalDrawing, pFull.finalDrawing)
    let (dOv, dOne, dFull) := (pOv.totalDuration, pOne.totalDuration, pFull.totalDuration)
    match pOne.toSceneTimeline 8 with
    | .ok tlOne =>
      let declsOk := match tlOne.frames.back? with
        | some last => last.value.declarations.any fun (_, n) => n == ``perp_bisector_mem
        | none => false
      fOv.geometry == fOne.geometry &&
      fOne.geometry == fFull.geometry &&
      dOv == 3 && dOne == (11/2 + 1/4) && dFull == (8 + 1/2) &&
      declsOk
    | _ => false
  | _, _, _ => false

-- 5. Excerpt focus mode: focuses on bisect_AB with prerequisite A, B and drops bisect_BC.
#guard
  match twoBisectorsPlan.compile (Scope.focusOn "bisect_AB") with
  | .error _ => false
  | .ok pFoc =>
    let f := pFoc.finalDrawing
    f.references.contains "A" &&
    f.references.contains "bisAB" &&
      !(f.references.contains "bisBC")

def tagged (r : String) (x : Point ℚ) (deps : List String := []) : Plan String :=
  .step {kind := .witness, clip := Animation.constant ((point x).ref r), dependsOn := deps}

def guide : Plan String :=
  .step {kind := .guide, clip := Animation.constant ((point A).ref "guide")}

def midpoint (x : Point ℚ) : Plan String :=
  .group {id := "mid", exports := ["M"]} (tagged "M" M₁) [guide, tagged "M" x]

@[simp] theorem tagged_exports (r : String) (x : Point ℚ) (deps : List String) :
    (tagged r x deps).exportedGeometry = [(r, .point x)] := by
  rw [tagged, Plan.exportedGeometry]
  rfl

theorem midpoint_contract (x : Point ℚ) : (midpoint x).Coherent ↔ x = M₁ := by
  have hg : guide.exportedGeometry = [] := by rw [guide, Plan.exportedGeometry]; rfl
  have hc : guide.Coherent := by simp [guide, Plan.Coherent]
  have ht (y : Point ℚ) : (tagged "M" y).Coherent := by simp [tagged, Plan.Coherent]
  rw [midpoint, Plan.Coherent]
  simp [hg, hc, ht, GroupMeta.publish]

theorem sameResult : (midpoint M₁).Coherent := (midpoint_contract _).mpr rfl

-- The same name and a true theorem about M₁ cannot certify M₂.
example : ¬ (midpoint M₂).Coherent := by
  rw [midpoint_contract]
  decide +kernel

def isMid (xs : Exports String) : Prop :=
  ∃ x, ("M", Geometry.point x) ∈ xs ∧ dist2 A x = dist2 B x

def certified : CertifiedPlan String _ Plan.exportedGeometry isMid :=
  ⟨midpoint M₁, M₁, by simp [midpoint, Plan.exportedGeometry, GroupMeta.publish],
    perp_bisector_mem.2.2.2.2⟩

example {sc : Scope} {r : ResolvedPlan String} (whole : sc.focus = none)
    (h : (midpoint M₁).resolve sc = .ok r) : isMid r.exportedGeometry := by
  rw [Plan.resolve_preserves_exports sameResult whole h]
  exact certified.correct

#guard (nestedPlan.resolve (.expand "inner")).toOption.any (fun p => p.tree.steps.length == 4)
#guard (nestedPlan.resolve { overrides := [("outer", 0), ("inner", 1)] }).toOption.isNone
#guard (nestedPlan.resolve (.expand "missing")).toOption.isNone
#guard (nestedPlan.resolve { overrides := [("outer", 1), ("outer", 1)] }).toOption.isNone
#guard (nestedPlan.compile { guideMode := .keepFaded 2 }).toOption.isNone
#guard (nestedPlan.compile { guideMode := .retireFade 0 }).toOption.isNone
#guard ((Plan.group {id := "empty"} guide []).resolve .full).toOption.isNone

def deep : Nat → Plan String
  | 0 => tagged "bottom" B
  | n+1 => .group { id := toString n } guide [deep n]

#guard ((deep 70).select .full .unlimited).ids.length == 70

def root : Plan String := .seq [guide, tagged "M" M₁]
#guard match root.compile .full with
  | .ok c => c.totalDuration == 9/4 && c.finalDrawing.references == ["M"] &&
      c.clips.back?.any fun f => (f.value Time.finish).drawing == c.finalDrawing
  | _ => false
#guard match root.compile .overview with
  | .ok c => c.clips.size == 1 && c.finalDrawing.references == ["M"]
  | _ => false
#guard match root.compile { guideMode := .keepFaded (1/4) } with
  | .ok c => c.clips.size == 2 && c.finalDrawing.marks.head?.any (·.pen.paint.opacity == 1/4) &&
      c.clips.back?.any fun f => (f.value Time.finish).drawing == c.finalDrawing
  | _ => false

def branchy : Plan String := .seq [
  tagged "other" A, tagged "source" B,
  .group {id := "prior"} (tagged "unused" B) [tagged "needed" P₁ ["source"]],
  .group {id := "target"} (tagged "M" M₁ ["other"]) [tagged "M" M₁ ["needed"]]]

#guard match branchy.compile {focus := some "target", overrides := [("prior", 1), ("target", 1)]} with
  | .ok c => c.finalDrawing.references == ["source", "needed", "M"]
  | _ => false
#guard ((branchy.select .full .unlimited).lint).toOption.isSome
#guard ((branchy.select (.focusOn "target") (.limited 0)).lint).toOption.isNone
#guard ((tagged "M" M₁ ["external"]).select .full .unlimited |>.lint ["external"]).toOption.isSome
#guard (branchy.resolve (.focusOn "target")).toOption.isNone
#guard (branchy.resolve (.focusOn "target") ["needed"]).toOption.isSome

def exclusive : Plan String :=
  .group {id := "both"} (midpoint A) [nestedPlan]

#guard (exclusive.resolve {overrides := [("mid", 1), ("inner", 1)]}).toOption.isNone
#guard (exclusive.resolve (.expand "mid")).toOption.any (·.tree.ids == ["both", "mid"])
#guard ((midpoint A).select .full .unlimited).exportedGeometry != (midpoint A).exportedGeometry

end PlanTests
