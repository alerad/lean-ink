import Lean.Elab.Term
import Lean.Elab.Deriving.ToExpr
import Ink.Graphics.Import

/-!
# Icons as literal data

Story: `Ink.Graphics`.

The SVG reader is ordinary (partly `partial`) code: running it with `#eval` is fine, but the
kernel cannot unfold it, so a definition made with `Icon.ofSvg!` or `Shape.ofPath!` cannot be
checked by `decide`. These elaborators run the reader while elaborating and leave the result as
plain data (constructors and rational literals), which `decide +kernel` evaluates.

* `svg% "<svg …>"`: an icon from SVG text; the reader's notes become warnings.
* `svg_file% "path.svg"`: an icon from a file (relative to the working directory, the project
  root in the editor).
* `path% "M0 0 L1 1"`: the contours of path data, for shapes drawn in Lean.
-/

namespace Ink

open Lean Elab Term Meta

deriving instance ToExpr for Seg
deriving instance ToExpr for Contour
deriving instance ToExpr for Xform
deriving instance ToExpr for Color
deriving instance ToExpr for Paint
deriving instance ToExpr for FillRule
deriving instance ToExpr for Cap
deriving instance ToExpr for Join
deriving instance ToExpr for Stroke
deriving instance ToExpr for Shape
deriving instance ToExpr for Icon

/-- An icon from SVG text, as literal data. -/
syntax (name := svgLit) "svg% " str : term

/-- An icon from an SVG file, as literal data. -/
syntax (name := svgFileLit) "svg_file% " str : term

/-- The contours of SVG path data, as literal data. -/
syntax (name := pathLit) "path% " str : term

/-- The icon of SVG text as an expression, warning about every note. -/
def iconExpr (ref : Syntax) (text : String) : TermElabM Expr := do
  match Icon.parseSvg text with
  | .error e => throwErrorAt ref e
  | .ok imp =>
    for n in imp.notes do logWarningAt ref m!"not modelled: {n}"
    return toExpr imp.icon

elab_rules : term
  | `(svg% $s:str) => iconExpr s s.getString
  | `(svg_file% $s:str) => do
    let text ← try IO.FS.readFile s.getString
      catch e => throwErrorAt s m!"cannot read {s.getString}: {e.toMessageData}"
    iconExpr s text
  | `(path% $s:str) => do
    match Svg.pathData s.getString with
    | (cs, none) => return toExpr cs
    | (_, some e) => throwErrorAt s e

end Ink
