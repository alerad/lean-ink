# One construction, several explanations

A `Plan R` groups steps into alternative compact and detailed explanations.
See [the two bisectors](../Tests/Plan.lean) for a complete example.

- `p.resolve .overview` selects compact branches and hides guides.
- `p.resolve .guided` opens one level. `p.resolve .full` has no depth limit.
- `p.resolve (.expand "inner")` opens the path to the named group, even
  inside a compact branch. Explicit ancestor choices win; unreachable,
  duplicate or unknown requests return errors.
- `p.resolve (.focusOn "inner")` keeps the target and faint stills of earlier
  prerequisite steps in original order. It follows only selected branches.
  If a producer must be expanded, add its override. Pass external inputs
  as the last argument, e.g. `p.resolve (.focusOn "inner") ["A"]`.
  For optional order and export checks, use `resolved.tree.lint ["A"]`.

Resolution returns `Except String (ResolvedPlan R)`. The result carries the
guide policy and has no alternative branches. Use `resolved.compile` or
`p.compile scope` to get an `Except String (CompiledPlan R)`. Reuse its
`finalDrawing`, `totalDuration`, `toStoryboard` and `toSceneTimeline fps`.
All three plan types are animation sources. Raw plans default to full detail.

Each group and the root own their guides. A plain sequence does not retire
guides. Hiding omits guide clips; keeping applies the requested absolute
opacity once from first appearance; retirement fades from the existing
opacity and ends on the persistent drawing. Empty playback is an error.

## What survives a change of depth?

`Plan.exportedGeometry` observes ordered (reference, geometry) pairs on
non-guide marks at step completion. Groups publish only listed references.
`Plan.Coherent` requires those references to exist and both branches to agree
recursively. `Plan.resolve_preserves_exports` then proves the same observation
for every successful non-focused resolution. It does not certify intermediate
frames, renderer output, or that an author chose the right specification.
Use lawful reference equality. A `Prefab` links a theorem; a `CertifiedPlan`
requires a proof about the plan itself. See `midpoint_contract` in the tests:
reusing the same reference for a different point fails the contract.

[Animation](animation.md) · [Docs index](README.md)
