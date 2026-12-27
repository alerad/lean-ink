import Ink.Graphics.Grey
import Ink.Graphics.Png

/-!
# Drawable things, sheets and files

Story: `Ink`.

* `Drawable`: what can be rendered, to SVG and to pixels. Instances: constructions, pixel images
  and lattice ink (`Ink.Render`), icons (`Ink.Graphics`).
* `Sheet`: several labelled drawings in a grid, itself drawable (labels appear in SVG only).
* `toSvg`, `toPng`, `writeSvg`, `writePng`: text and bytes of a drawing, and writing them to
  files: `#eval Ink.writePng "out/p.png" p`.
-/

namespace Ink

open Svg

/-- Something that can be rendered. -/
class Drawable (α : Type) where
  /-- An `<svg>` element with its pixel `width` and `height` set. -/
  svg : Style → α → Xml
  /-- The drawing as grey pixels. -/
  bitmap : Style → α → Bitmap

/-! ## Sheets -/

/-- Labelled drawings laid out in a grid, `cols` per row, each in a `size × size` cell, with
`gap` pixels of paper between cells. -/
structure Sheet (α : Type) where
  items : List (String × α)
  cols : Nat := 4
  gap : Nat := 16

/-- Label height in pixels under each cell of a sheet. -/
def Sheet.labelHeight (s : Style) : Nat := max 12 (s.size / 8)

instance {α : Type} [Drawable α] : Drawable (Sheet α) where
  svg s sh :=
    let cols := max 1 sh.cols
    let rows := (sh.items.length + cols - 1) / cols
    let lh := Sheet.labelHeight s
    let cellW := s.size + sh.gap
    let cellH := s.size + lh + sh.gap
    let W := cols * cellW
    let H := rows * cellH
    let items := sh.items.zipIdx.flatMap fun ((name, a), i) =>
      let x := (i % cols) * cellW + sh.gap / 2
      let y := (i / cols) * cellH + sh.gap / 2
      [((Drawable.svg s a).attr "x" (toString x)).attr "y" (toString y),
        .elem "text" [("x", toString (x + s.size / 2)), ("y", toString (y + s.size + lh * 3 / 4)),
          ("text-anchor", "middle"), ("font-family", "sans-serif"),
          ("font-size", toString (lh * 3 / 4)), ("fill", s.ink)] [.text name]]
    svgFrame W H 0 0 W H (s.background 0 0 W H ++ items)
  bitmap s sh := Id.run do
    let cols := max 1 sh.cols
    let rows := (sh.items.length + cols - 1) / cols
    let cell := s.size + sh.gap
    let mut b := Bitmap.blank (cols * cell) (rows * cell) s.paperByte
    for ((_, a), i) in sh.items.zipIdx do
      b := b.blit (Drawable.bitmap s a) ((i % cols) * cell + sh.gap / 2)
        ((i / cols) * cell + sh.gap / 2)
    return b

/-! ## Output -/

/-- The SVG document of a drawing. -/
def toSvg {α : Type} [Drawable α] (a : α) (s : Style := {}) : String :=
  document (Drawable.svg s a)

/-- The PNG bytes of a drawing. -/
def toPng {α : Type} [Drawable α] (a : α) (s : Style := {}) : ByteArray :=
  Png.encode (Drawable.bitmap s a)

/-- Create the parent directory of a file, if it has one. -/
def ensureParent (path : System.FilePath) : IO Unit := do
  if let some dir := path.parent then
    if dir.toString != "" then IO.FS.createDirAll dir

/-- **Write a drawing to an SVG file.** Relative paths are relative to the working directory
(the project root, in the editor). -/
def writeSvg {α : Type} [Drawable α] (path : System.FilePath) (a : α) (s : Style := {}) :
    IO Unit := do
  ensureParent path
  IO.FS.writeFile path (toSvg a s)

/-- **Write a drawing to a PNG file.** -/
def writePng {α : Type} [Drawable α] (path : System.FilePath) (a : α) (s : Style := {}) :
    IO Unit := do
  ensureParent path
  IO.FS.writeBinFile path (toPng a s)

/-- Lake prepends Lean's libraries to the loader path. System renderers need
the host libgcc instead. Preserve other search paths and the parent environment. -/
def External.rendererEnv : IO (Array (String × Option String)) := do
  let some root ← IO.getEnv "LEAN_SYSROOT" | return #[]
  let some path ← IO.getEnv "LD_LIBRARY_PATH" | return #[]
  let lib := (System.FilePath.mk root / "lib").toString
  let dirs := (path.splitOn ":").filter fun dir => dir != lib && dir != lib ++ "/lean"
  return #[("LD_LIBRARY_PATH", if dirs.isEmpty then none else some (String.intercalate ":" dirs))]

/-- Opt-in publication export through librsvg, preserving SVG labels, colours and paper.
Unlike `writePng` this needs the external program `rsvg-convert` on PATH. -/
def writeColorPng {α : Type} [Drawable α] (path : System.FilePath) (a : α)
    (s : Style := {}) : IO Unit := do
  ensureParent path
  IO.FS.withTempFile fun h tmp => do
    h.putStr (toSvg a s)
    h.flush
    let result ← IO.Process.output {
      cmd := "rsvg-convert", env := ← External.rendererEnv
      args := #["-o",path.toString,tmp.toString]}
    unless result.exitCode == 0 do
      throw (IO.userError result.stderr)
end Ink
