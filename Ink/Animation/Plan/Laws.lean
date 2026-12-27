import Ink.Animation.Plan.Meaning
namespace Ink.Plan
variable {R : Type}

theorem fadeGuides_step_support (s : Step R) (op : ℚ) (t : Time) :
    ((s.clip t).opacity op).support = (s.clip t).support := by
  simp [Figure.opacity]

theorem dropKind_idem (k : StepKind) (p : Plan R) :
    (p.dropKind k).dropKind k = p.dropKind k := by
  cases p with
  | empty => simp [dropKind]
  | step s => by_cases h : (s.kind == k) <;> simp [dropKind, h]
  | seq xs =>
    simp only [dropKind, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => dropKind_idem k x
  | group m c xs =>
    simp only [dropKind, List.map_map, dropKind_idem k c]
    congr 1
    exact List.map_congr_left fun x _ => dropKind_idem k x
termination_by p

variable [BEq R]

theorem fadeGuides_exports (op : ℚ) (p : Plan R) :
    (p.fadeGuides op).exportedGeometry = p.exportedGeometry := by
  cases p with
  | empty => simp [fadeGuides, exportedGeometry]
  | step s =>
    by_cases h : (s.kind == .guide) <;>
      simp [fadeGuides, exportedGeometry, Step.exportedGeometry, h]
  | seq xs =>
    simp only [fadeGuides, exportedGeometry, List.flatMap_map]
    exact List.flatMap_congr fun x _ => fadeGuides_exports op x
  | group m c xs => simp only [fadeGuides, exportedGeometry, fadeGuides_exports op c]
termination_by p


theorem select_preserves_exports (sc : Scope) (d : Depth) (p : Plan R) (h : p.Coherent) :
    (p.select sc d).exportedGeometry = p.exportedGeometry := by
  cases p with
  | empty => simp [select, exportedGeometry, Selected.exportedGeometry]
  | step s => simp [select, exportedGeometry, Selected.exportedGeometry]
  | seq xs =>
    rw [Coherent] at h
    simp only [select, Selected.exportedGeometry, exportedGeometry, List.flatMap_map]
    apply List.flatMap_congr
    intro x hx
    exact select_preserves_exports sc d x (h x hx)
  | group m c xs =>
    rw [Coherent] at h
    obtain ⟨hc, hx, _, he⟩ := h
    rw [select, exportedGeometry]
    split
    · simp only [Selected.exportedGeometry, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, select_preserves_exports sc _ c hc]
    · rw [Selected.exportedGeometry, List.flatMap_map, ← he]
      apply congrArg (GroupMeta.publish m)
      apply List.flatMap_congr
      intro x hmem
      exact select_preserves_exports sc _ x (hx x hmem)
termination_by p

theorem resolve_preserves_exports {p : Plan R} {sc : Scope} {r : ResolvedPlan R}
    (h : p.Coherent) (whole : sc.focus = none) (hr : p.resolve sc = .ok r) :
    r.exportedGeometry = p.exportedGeometry := by
  unfold resolve at hr
  simp only [whole] at hr
  split at hr
  · contradiction
  · cases hr
    exact select_preserves_exports sc _ p h

end Ink.Plan
