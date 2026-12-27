# Ink figures • draw a claim, check it, inspect its proof

[Tests/Quickstart.lean](../Tests/Quickstart.lean) is the executable version.
Run `lake build`, then `lake env lean Tests/Quickstart.lean`. In Lean's editor,
put the cursor on a drawing command to see the infoview.

```lean
import Ink
open Ink

def A : Point ℚ := ⟨-3,0⟩
def B : Point ℚ := ⟨3,0⟩
def P : Point ℚ := ⟨0,4⟩
def Q : Point ℚ := ⟨0,-4⟩
def C := Circle.through A P
def D := Circle.through B P

#draw (draw C + draw D)
example : C.r2 = 25 := by decide +kernel
theorem upper : C.On P ∧ D.On P :=
  ⟨Circle.on_through A P, Circle.on_through B P⟩
example : C.On Q ∧ D.On Q := by decide +kernel
```

The radius **squared** is 25. No square root was needed. The upper point is
on both circles by construction. For the lower point Lean checks the two
equations. But could there be a third? Subtracting the circle equations
forces x = 0; factoring y² − 16 leaves only ±4. See `intersections` in the
test for the proof about **every** rational point, not a pixel sample.

```lean
def lens := figure [(draw C).blue, (draw D).purple,
  (Ink.segment A B).gray.dashed, (Ink.segment P Q).red,
  (point P).red.label "P", (point Q).red.label "Q"]
#draw lens
#draw (lens.beside lens.reflectHorizontal).shared
example : lens.red.support = lens.support := by simp
#eval writeSvg "out/lens.svg" lens {size := 512}
```

![Two intersecting circles, blue and purple, with a dashed gray segment between their centers and a red vertical chord joining labeled intersections P and Q](assets/lens.svg)

## From marks to meaning

```lean
inductive Vertex | a | b | p | q deriving DecidableEq, Repr

def named : Figure ℚ Vertex := figure [
  (point A).ref .a, (point B).ref .b, (point P).ref .p, (point Q).ref .q,
  (Ink.segment A P).refs [.a,.p], (Ink.segment B P).refs [.b,.p]]

def scene := named.scene |>.describe .p "Upper intersection"
  |>.dependsOn .p [.a,.b] |>.dependsOn .q [.a,.b] |>.evidence .p ``upper
#explore (scene.beside scene.graph).linked
#explore (stages [("Centers", points [A,B]), ("Lens", lens)])
```

![The named geometry side by side with its linked dependency graph from intersections p and q to centers a and b](assets/lens-scene.svg)

In `scene.graph`, arrows point from each reference to its prerequisites.
Independent inputs form the bottom row. Cyclic graphs use a curved row
instead of dependency levels. Dense diagrams can still have crossings;
use `scene.closure r` for the exact breadth-first list, including `r`.

Hover or focus a mark, click to pin it, Shift-click to add, drag to pan,
Escape to reset. Use `.layer "guides"` to make a group toggleable. The
inspector looks up the declaration's actual type in Lean. The *association*
between a reference and a declaration is supplied by the author, not inferred
or verified by the viewer. Declare relationships explicitly; two coincident
objects need not have the same identity. A marked segment can refer to both
endpoints. Use `.only` for marks sharing **any** selected reference.

## API reference

| Need | Use |
|---|---|
| Exact positions/equations | `Point K`, `Line K` (ax + by = c), `Circle K` (center, r2) |
| Build | `point`, `points`, `Ink.segment`, `ray`, `lineABC`, `circleSq`, `Figure.arc`, `Figure.polyline`, `polygon`, `triangle`, `Figure.bezier` |
| Compose | `draw`, `drawAll`, `figure`, ordered `+`, `0`, `.beside`, `.shared`, `.sheet`, `stages` |
| Change presentation | `.style` on existing Stroke, `.width`, `.dashed`, `.color`, `.opacity`, `.faint`, `.label` |
| Move objects | `.turn n` (quarter turns about origin), `.reflectHorizontal`, `.reflectVertical`, `.translate (x,y)`, `.scale k` for k : Kˣ |
| Change scalars | `.mapScalars f`, `.orbit f n`; arbitrary functions act on data, not necessarily incidence |
| Prove | `Circle.on_through`, `Line.on_map_iff`, `Circle.on_map_iff`, `Figure.map_comp`, `Figure.map_mapRefs`, `simp` |
| Compare | `=` includes paint order and metadata; `.geometry` drops paint/refs; `.support` is the set of centerline points over ordered K |
| Observe | `.seenFrom ⟨approx⟩` with approx : K → ℚ; `.bound r`, `.window lo hi` (enclosing square), `.zoom z`, `.scene.diagnostics` |
| Attach meaning | `.ref`, `.refs`, `.mapRefs`, `.references`, `.highlight`, `.only`, `.scene.property`, `.dependsOn`, `.dependencies`, `.dependents` |
| Extend | Implement `ToFigure K MyType` and, for direct rendering, `Projection K`. See Chord in the test. No viewer dependency in the plane module. |
| Output | `writeSvg` for labeled vectors; `writePng` for pure Lean grayscale with bundled labels; `writeColorPng` for labeled color via optional rsvg-convert (`lake env lean Tests/Color.lean`) |

Use `Figure.polyline [A,B,P]` for mathematical points. The older
`Ink.polyline first rest` still produces a Term. A Figure doesn't require a
field to exist. A Projection supplies display values, **not** a correctness
certificate. Scalar maps need not preserve order, even when they are field
homomorphisms. The camera rounds radii only after projection; the theorem
`Camera.Frame.roundtrip` concerns the rational camera, not rasterization.

### Circular arcs

A `CircularArc K` contains a supporting circle, start, finish and direction.
`Valid` checks both endpoints. For distinct endpoints, `On` selects the
circle on the right of the directed chord for counterclockwise strokes,
on the left for clockwise strokes. Both include the endpoints. Equal endpoints
give a singleton on a valid arc and no visible stroke. `reverse` traverses the
same set backwards; `complement` flips direction without swapping endpoints.
`SameSide A B P Q` and `OppositeSide A B P Q` are strict tests relative to AB.

Use `draw a` or `Figure.arc a` and the usual Figure operations. Reflections flip direction.
Custom `Geometry.transform` calls must now specify a direction map
(`id` or `Direction.reverse`); shear and nonuniform scale do not generally
preserve circles. Camera fitting uses the endpoints and the cardinal extrema on the selected arc, not the entire supporting circle. See [framing](scheduling.md#framing).
Projection can perturb incidence: diagnostics report mismatched endpoints,
while display uses SVG endpoint arcs and native raster flattening.
`Projection.precomp` and `Figure.projected_mapScalars` relate scalar transport
to observation. See [animated strokes](animation.md#compass-strokes).

[Docs index](README.md)
