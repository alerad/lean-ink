# Ink release notes

## Unreleased

- Bundle number-set symbols (ℕ ℤ ℚ ℝ ℂ) for native and outlined text.
- Centre mixed-size animated SVG frames like GIF and MP4.
- Draw directed, layered dependency graphs and visit each reachable reference once.

## 0.1.0

For Lean and Mathlib **v4.35.0**. [Install](docs/getting-started.md#use-ink-in-an-existing-project) · [Examples](docs/gallery.md)

- Draw exact figures and inspect linked references in the infoview. Import `Ink.Widget` for `#draw`, `#explore`, `#animate` and `#drag`.
- Compose [pages](docs/pages.md) with rectangular viewports, measured labels, clipping and typed exploration.
- Animate rational motions, trace loci, invert lines and circles, and morph marks by reference. [Try the examples](docs/animation.md#loci-and-dragging).
- Compile alternative explanations from a single plan. [Export preservation](docs/plans.md#what-survives-a-change-of-depth) requires coherent branches and excludes focus.
- Export SVG, PNG, animated SVG, GIF and MP4. [Rendering dependencies](docs/animation.md#export) are optional for editor use.

[Compass](docs/gallery.md#beyond-the-gallery) demonstrates how to reuse a verified construction in a linked diagram. Theorems concern mathematical data, not rendered pixels.

### Migrating from pre-release Ink

Replace `QAff` with `Affine2 ℚ` (row-major; use
`Affine2.ofSvgMatrix` for SVG order). Use `reflectVertical` for a fixed x
and `reflectHorizontal` for a fixed y. Figure scalar maps are now
`mapScalars`; `mapMarks` changes whole marks. `Camera.compile` returns a
`CompiledScene`; use `compiled.items` for the mark list and
`compiled.svg style ids` instead of `Camera.svg style items ids`. `Layer.ink` now takes a
`Paint`, not CSS text. Layers use ordinary paint order and opacity instead
of minimum grayscale, and thin construction strokes no longer have a
minimum pixel radius.
