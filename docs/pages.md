# Composing a page

Use a `Page R` for physical layout, a `Figure K R` for geometry. Page coordinates
start at the upper left and increase downwards. A page has its own natural
pixel size; `Style.canvas` overrides it. Older drawings still use `Style.size`
when no canvas is supplied.

```lean
import Ink
open Ink

def key : Page String :=
  { size := ⟨320,80⟩
    elements := [.interactive ⟨["rate"],"labels",0⟩
      (.text (Text.label "Δ rate ≤ 5%" 320 80 24))]
    annotations := [{ref := "rate",properties := [("Unit","percent")]}] }

#draw key
#explore key
#eval writeSvg "key.svg" {key with textMode := .outlines}
#eval writePng "key.png" key
```

[Tests/Page.lean](../Tests/Page.lean) exercises transforms, clipping, text,
animation and inspection. For rendering without Mathlib or the widget stack,
import `Ink.Page.Raster`; for SVG trees alone, import `Ink.Page.Svg`.

## Coordinates and clipping

- `Size.rect` covers the canvas. `Rect.grid cols rows` returns row-major cells.
  Splits take a width or height, not a fraction. Insets subtract their margins;
  keep opposing margins within the available extent. Containment includes
  edges; intersection returns only positive-area overlaps.
- `Viewport.mapping` maps a positive-extent y-up world to a y-down screen.
  `.meet` fits uniformly; `.slice` crops uniformly; `.stretch` scales the axes
  independently. `Camera.inViewport` returns a clipped page for a projected
  scene. `Viewport.down` instead takes y-down input. `Icon.toPage` fits an icon.
- Groups paint in list order. A transform applies to its subtree, including
  nested clip boxes. SVG uses nested viewports, not global clip IDs. Native
  grayscale composites the subtree against the existing pixels using the
  transformed box's antialiased coverage. Rasterization is approximate.
  A sheet's canvas sets the cell size, not the whole sheet.

## Text

`t.measure bundled` returns advance, line metrics and a baseline-relative
ink enclosure. `t.bounds bundled` accounts for placement and uses a conservative
square for nonzero rotation. `fit` shrinks and centers; `fit?` also checks
the remeasured result. `wrap` breaks on spaces, leaving long words intact;
`truncate` shortens by code point. Use positive sizes and nonnegative boxes.

Native pixels and SVG `.outlines` use the page's vector font. The regular
[DejaVu Sans subset](../assets/fonts/dejavu/LICENSE_DEJAVU) includes Latin,
Greek, digits, arrows and math symbols including ℕ, ℤ, ℚ, ℝ and ℂ. Missing characters use U+FFFD.
Run `python3 scripts/font.py` to regenerate the checked-in outlines and
kerning; [provenance](../assets/fonts/dejavu/provenance.json) records versions.
The alternative `bitmapFont` uses the original 3×5 cells. These are single
faces, not shaping engines: no script shaping, automatic weight/italic
selection or formula layout. SVG `.live` keeps selectable text, family,
weight and italic; the host chooses the actual font. Supply a `SystemFont`
metrics callback for externally measured runs and use `writeColorPng` for
external rasterization. Live metrics can differ from the bundled face.

## Interaction and proof scope

An occurrence identifies one mark in a panel. Reuse it for pieces that
should respond together; use stable refs across panels or frames. Pages
collect refs recursively. For custom `Explorable` documents, list all refs
in each panel and use its supplied encoder with `Interaction.decorate`.
The widget gets attribute names and version from `ExplorerProtocol`.

See [layout laws](../Ink/Layout/Laws.lean), [camera laws](../Ink/Bridge/Page.lean)
and [text laws](../Ink/Bridge/Text.lean). These concern exact arithmetic
before SVG rounding and rasterization. Outline containment assumes the
point lies in a positioned glyph box; it does not certify the font extractor.
Fit containment applies to successful checked fits. The append theorem is
for advance, including the boundary pair's kerning and tracking.

[Docs index](README.md)
