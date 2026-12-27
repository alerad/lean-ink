# Ink release notes

## 0.1.0 · release candidate

For Lean and Mathlib **v4.35.0**. [Install](docs/getting-started.md#use-ink-in-an-existing-project) · [Examples](docs/gallery.md)

- Draw exact figures and inspect linked references in the infoview. Import `Ink.Widget` for `#draw`, `#explore`, `#animate` and `#drag`.
- Animate rational motions, trace loci, invert lines and circles, and morph marks by reference. [Try the examples](docs/animation.md#loci-and-dragging).
- Compile alternative explanations from a single plan. [Export preservation](docs/animation.md#what-survives-a-change-of-depth) requires coherent branches and excludes focus.
- Export SVG, PNG, animated SVG, GIF and MP4. [Rendering dependencies](docs/animation.md#export) are optional for editor use.

[Compass](docs/gallery.md#beyond-the-gallery) demonstrates how to reuse a verified construction in a linked diagram. Theorems concern mathematical data, not rendered pixels.
