import Ink.Render
import ProofWidgets.Component.HtmlDisplay

/-!
# Drawings in the infoview

Story: `Ink`.

* `Xml.toHtml`, `toHtml`: a drawing as ProofWidgets HTML (SVG attributes in the camel case
  React expects).
* `#draw t`: show a drawing in the infoview; `#draw (s := {size := 128, pen := 1/16}) t` with a
  style.
-/

namespace Ink

open ProofWidgets Lean

/-- `stroke-width ↦ strokeWidth`: React's names for SVG attributes. -/
def camelCase (k : String) : String :=
  match k.splitOn "-" with
  | [] => k
  | w :: ws => w ++ String.join (ws.map String.capitalize)

/-- An SVG node as HTML for the infoview. -/
partial def Xml.toHtml : Xml → Html
  | .text s => .text s
  | .elem tag attrs children =>
    .element tag (attrs.map fun (k, v) => ((if k.startsWith "data-" then k else camelCase k), Json.str v)).toArray
      (children.map Xml.toHtml).toArray

/-- A drawing as HTML for the infoview. -/
def toHtml {α : Type} [Drawable α] (a : α) (s : Style := {}) : Html :=
  (Drawable.svg s a).toHtml

/-- `#draw t` shows the drawing `t` in the infoview; `#draw (s := style) t` sets the style. -/
syntax (name := drawCmd) "#draw " (atomic("(" &"s" " := ") term ")")? term : command

-- Panel lookup needs canonical positions at both ends of the expanded #html command.
macro_rules
  | `(#draw $t:term) => do
    return (← `(#html Ink.toHtml $t)).raw.setInfo (Lean.SourceInfo.fromRef (← Lean.getRef) (canonical := true))
  | `(#draw (s := $s) $t:term) => do
    return (← `(#html Ink.toHtml $t $s)).raw.setInfo (Lean.SourceInfo.fromRef (← Lean.getRef) (canonical := true))

end Ink
