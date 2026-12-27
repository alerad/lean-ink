# Learning Ink

Start with a picture you can change. Predict what should stay true, then ask Lean to check it.

| Route | Read | Finish when you can… |
| --- | --- | --- |
| First session | [Getting started](getting-started.md) | Switch between a still drawing and a moving point |
| Building a proof | [Reasoning with Ink](reasoning.md) | Choose a predicate and prove it for arbitrary time |
| Using Ink in a project | [Recipes](recipes.md) | Inspect references, compare strokes or save a movie |
| Composing a page | [Pages](pages.md) | Place measured labels and clip interactive shapes |
| Looking up names | [API map](api.md) | Identify the type, import and theorem for your task |
| Checking assumptions | [Semantics](semantics.md) | Explain the difference between a path, its support and a rendered frame |

## Go further

- [Drag a point and trace a midpoint](animation.md#loci-and-dragging) · [Invert or morph](animation.md#inversion-and-morphs).
- [Explain a construction at several depths](plans.md) · [Schedule frames and choose cameras](scheduling.md) · [Explore Compass](gallery.md#beyond-the-gallery).

- [Seven worked examples](gallery.md) — pictures, proofs and editable sources.
- [Figures and scenes](figures.md) — prove a two-circle intersection, then inspect it.
- [Animation reference](animation.md) — playback, arcs, dragging and export.
- [Development](development.md) — build the library and run the regression suite.

## Example files

Each example is independent. Open one file at a time in the Ink project. Run the corresponding command from the project root to check elaboration. Inspect the infoview separately for visual output.

```sh
lake build
lake env lean docs/examples/First.lean
lake env lean docs/examples/Diameter.lean
lake env lean docs/examples/Explore.lean
lake env lean docs/examples/Compare.lean
```

The [front page](../README.md) uses the complete [diameter example](examples/Diameter.lean). The [first session](examples/First.lean) asks a different question about the same arc. The [explorer](examples/Explore.lean) and [comparison](examples/Compare.lean) examples can be read in either order.
