import Ink.Animation.Plan.Resolve

namespace Ink
variable {R α : Type}

def EquivalentUnder (observe : Plan R → α) (p q : Plan R) : Prop :=
  observe p = observe q

/-- Unlike a Prefab's theorem link, the proof must concern this very plan. -/
structure CertifiedPlan (R α : Type) (denote : Plan R → α) (spec : α → Prop) where
  plan : Plan R
  correct : spec (denote plan)

abbrev Exports (R : Type) := List (R × Geometry ℚ)

/-- Ordered pairs from actual tagged marks, not the declared handles.
Guides, untagged marks and styling are not part of this observation. -/
def Step.exportedGeometry (s : Step R) : Exports R :=
  if s.kind == .guide then [] else
    (s.clip Time.finish).marks.flatMap fun m => m.refs.map (·, m.geom)

variable [BEq R]

def GroupMeta.publish (m : GroupMeta R) (xs : Exports R) :=
  xs.filter fun x => m.exports.contains x.1

/-- Compact semantics. Nested groups expose only their public results. -/
def Plan.exportedGeometry : Plan R → Exports R
  | .empty => []
  | .step s => s.exportedGeometry
  | .seq xs => xs.flatMap exportedGeometry
  | .group m c _ => m.publish c.exportedGeometry

def Selected.exportedGeometry : Selected R → Exports R
  | .step s => s.exportedGeometry
  | .seq xs => xs.flatMap exportedGeometry
  | .group m _ xs => m.publish (xs.flatMap exportedGeometry)

def ResolvedPlan.exportedGeometry (p : ResolvedPlan R) := p.tree.exportedGeometry

/-- Local contracts suffice: every declared export exists and the two branches
agree on its tagged geometry, even when their auxiliary drawings differ. -/
def Plan.Coherent : Plan R → Prop
  | .empty | .step _ => True
  | .seq xs => ∀ x ∈ xs, x.Coherent
  | .group m c xs =>
    c.Coherent ∧ (∀ x ∈ xs, x.Coherent) ∧
    (∀ r ∈ m.exports, r ∈ c.exportedGeometry.map Prod.fst) ∧
    m.publish (xs.flatMap exportedGeometry) = m.publish c.exportedGeometry

end Ink
