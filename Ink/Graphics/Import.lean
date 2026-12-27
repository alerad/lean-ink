import Ink.Core.Xml
import Ink.Graphics.Parse

/-!
# SVG files as icons

Story: `Ink.Graphics`.

An SVG document becomes an `Icon` with no loss of geometry: paths keep every segment and arc as
written, and `rect`, `circle`, `ellipse`, `line`, `polyline` and `polygon` become the paths SVG
defines them to be (arcs included, so a circle is exact). Presentation attributes and inline
`style` declarations are inherited as SVG prescribes; `opacity` multiplies into each shape's paints
and `transform`s accumulate on each shape. `use` of an element by `#id` is followed.

Nothing is dropped silently: everything that would change the picture but is not modelled
(gradients, clipping, masks, filters, text, images, `<style>` sheets, nested viewports, unknown
attributes) is skipped and named in `Imported.notes`. Attributes with no visual effect (`id`,
`class`, `aria-*`, `data-*`, …) are ignored.

* `Imported`: an icon and the notes of what it does not model.
* `Icon.parseSvg`, `Icon.readSvg`, `Icon.ofSvg!`: SVG text or a file to an icon.
* `Shape.ofPath!`: a shape from path data, for icons drawn in Lean.
-/

namespace Ink

open Svg

/-- An imported icon, with notes naming everything in the file that it does not model. -/
structure Imported where
  icon : Icon
  notes : List String
  deriving Repr, Inhabited

namespace Svg

/-- The inherited presentation properties, and the accumulated non-inherited ones. -/
structure Props where
  fill : Option Color := some (.rgb 0 0 0)
  fillOpacity : Rat := 1
  fillRule : FillRule := .nonzero
  stroke : Option Color := none
  strokeOpacity : Rat := 1
  strokeWidth : Rat := 1
  cap : Cap := .butt
  join : Join := .miter
  miterLimit : Rat := 4
  dashes : List Rat := []
  dashOffset : Rat := 0
  /-- The `color` property, which `currentColor` refers to; `current` is the style's ink. -/
  color : Color := .current
  visible : Bool := true
  /-- The product of the `opacity` of this element and its ancestors. -/
  opacity : Rat := 1
  /-- The transforms of the ancestors and this element, outermost first. -/
  xf : List Xform := []
  deriving Inhabited

/-- Presentation properties this importer models. -/
def modelled : List String :=
  ["fill", "fill-opacity", "fill-rule", "stroke", "stroke-opacity", "stroke-width",
   "stroke-linecap", "stroke-linejoin", "stroke-miterlimit", "stroke-dasharray",
   "stroke-dashoffset", "color", "visibility", "opacity", "transform", "display", "style"]

/-- Attributes with no effect on the picture, or that only matter inside elements this importer
skips (`clip-rule` applies only within a clip path). -/
def harmless (k : String) : Bool :=
  k ∈ ["id", "class", "version", "baseProfile", "role", "focusable", "overflow", "clip-rule",
    "enable-background", "xml:space", "lang", "xml:lang", "tabindex", "shape-rendering",
    "color-rendering", "image-rendering", "text-rendering", "color-interpolation",
    "color-interpolation-filters", "pointer-events", "cursor", "name", "unicode", "glyph-name",
    "horiz-adv-x", "title"] ||
  k.startsWith "xmlns" || k.startsWith "aria-" || k.startsWith "data-" ||
  k.startsWith "sodipodi:" || k.startsWith "inkscape:" || k.startsWith "on"

/-- The geometry attributes of each element. -/
def geometry (tag : String) : List String :=
  match tag with
  | "svg" => ["width", "height", "viewBox", "preserveAspectRatio", "x", "y"]
  | "path" => ["d", "pathLength"]
  | "rect" => ["x", "y", "width", "height", "rx", "ry"]
  | "circle" => ["cx", "cy", "r"]
  | "ellipse" => ["cx", "cy", "rx", "ry"]
  | "line" => ["x1", "y1", "x2", "y2"]
  | "polyline" | "polygon" => ["points"]
  | "use" => ["href", "xlink:href", "x", "y", "width", "height"]
  | _ => []

/-- The declarations of an inline `style`: `k: v; …`. -/
def styleDecls (s : String) : List (String × String) :=
  (s.splitOn ";").filterMap fun d =>
    match d.splitOn ":" with
    | k :: v :: rest =>
      let k := k.trimAscii.toString
      let v := (":".intercalate (v :: rest)).trimAscii.toString
      let v := if v.endsWith "!important" then (v.dropEnd 10).trimAscii.toString else v
      if k.isEmpty then none else some (k, v)
    | _ => none

/-- The importer's state: notes, and the elements by `id` (for `use`). -/
structure Ctx where
  ids : List (String × Xml)
  remaining : Nat := 100000
  notes : Array String := #[]

/-- The importer: notes accumulate as it goes. -/
abbrev M := StateM Ctx

/-- Record a note once. -/
def note (s : String) : M Unit :=
  modify fun c => if c.notes.contains s then c else { c with notes := c.notes.push s }

/-- A number between `0` and `1`. -/
def unit? (s : String) : Option Rat :=
  let s := s.trimAscii.toString
  if s.endsWith "%" then (number? (s.dropEnd 1).toString).map fun v => max 0 (min 1 (v / 100))
  else (number? s).map fun v => max 0 (min 1 v)

/-- Apply one presentation declaration. -/
def apply (tag : String) (p : Props) (k v : String) : M Props := do
  let v := v.trimAscii.toString
  if v == "inherit" then return p
  let paint (v : String) : M (Option (Option Color)) := do
    if v.startsWith "url(" then
      note s!"{tag}: paint server `{v}` (gradient or pattern) drawn in the fallback or current \
        colour"
      let fallback := ((v.splitOn ")").drop 1 |> ")".intercalate).trimAscii.toString
      return if fallback.isEmpty then some (some .current) else color? fallback
    return color? v
  let bad : M Props := do note s!"{tag}: `{k}=\"{v}\"` not understood, ignored"; return p
  match k with
  | "fill" => match ← paint v with
    | some c => return { p with fill := c } | none => bad
  | "stroke" => match ← paint v with
    | some c => return { p with stroke := c } | none => bad
  | "color" => match color? v with
    | some (some .current) => return p
    | some (some c) => return { p with color := c }
    | _ => bad
  | "fill-opacity" => match unit? v with
    | some a => return { p with fillOpacity := a } | none => bad
  | "stroke-opacity" => match unit? v with
    | some a => return { p with strokeOpacity := a } | none => bad
  | "opacity" => match unit? v with
    | some a => return { p with opacity := p.opacity * a } | none => bad
  | "fill-rule" => match v with
    | "nonzero" => return { p with fillRule := .nonzero }
    | "evenodd" => return { p with fillRule := .evenodd } | _ => bad
  | "stroke-width" => match length? v with
    | some w => if w ≥ 0 then return { p with strokeWidth := w } else bad | none => bad
  | "stroke-linecap" => match v with
    | "butt" => return { p with cap := .butt } | "round" => return { p with cap := .round }
    | "square" => return { p with cap := .square } | _ => bad
  | "stroke-linejoin" => match v with
    | "miter" => return { p with join := .miter } | "round" => return { p with join := .round }
    | "bevel" => return { p with join := .bevel }
    | "miter-clip" | "arcs" => note s!"{tag}: `stroke-linejoin: {v}` drawn as `miter`"
                               return { p with join := .miter }
    | _ => bad
  | "stroke-miterlimit" => match number? v with
    | some m => if m ≥ 1 then return { p with miterLimit := m } else bad | none => bad
  | "stroke-dasharray" =>
    if v == "none" then return { p with dashes := [] } else
    match numbers? (v.replace "px" "") with
    | some ds =>
      if ds.any (· < 0) then bad
      -- An odd list repeats to an even one; an all-zero list is a solid line.
      else if ds.all (· == 0) then return { p with dashes := [] }
      else return { p with dashes := if ds.length % 2 == 1 then ds ++ ds else ds }
    | none => bad
  | "stroke-dashoffset" => match length? v with
    | some o => return { p with dashOffset := o } | none => bad
  | "visibility" => return { p with visible := v == "visible" }
  | "transform" => match transform? v with
    | some xs => return { p with xf := p.xf ++ xs } | none => bad
  | "display" => return p
  | _ => bad

/-- The properties of an element: its parent's, then its attributes, then its `style`. Also
whether it is hidden by `display: none`, and the resolved declarations (`style` overrides
attributes). -/
def props (tag : String) (p : Props) (attrs : List (String × String)) :
    M (Props × Bool × List (String × String)) := do
  -- Resolve the cascade before composing inherited opacity and transforms.
  let st := ((attrs.lookup "style").map styleDecls).getD []
  let decls := (attrs.filter (·.1 != "style") ++ st).reverse.eraseDupsBy (fun a b => a.1 == b.1) |>.reverse
  let mut p := p
  let mut hidden := false
  for (k, v) in decls do
    if k == "display" then hidden := v.trimAscii.toString == "none"
    else if k ∈ modelled then p ← apply tag p k v
    else if k ∈ geometry tag || harmless k then pure ()
    else if k ∈ ["clip-path", "mask", "filter", "marker-start", "marker-mid", "marker-end",
        "marker", "vector-effect", "paint-order", "mix-blend-mode", "isolation"] then
      if v.trimAscii.toString != "none" then note s!"{tag}: `{k}` not modelled, ignored"
    else note s!"{tag}: attribute `{k}` not modelled, ignored"
  return (p, hidden, decls)

/-- A length attribute, `0` when absent. -/
def len (tag : String) (attrs : List (String × String)) (k : String) : M Rat := do
  match attrs.lookup k with
  | none => return 0
  | some v => match length? v with
    | some x => return x
    | none => note s!"{tag}: `{k}=\"{v}\"` (a percentage or unit) not understood, read as 0"
              return 0

/-- An optional length attribute. -/
def len? (tag : String) (attrs : List (String × String)) (k : String) : M (Option Rat) := do
  match attrs.lookup k with
  | none => return none
  | some v => match length? v with
    | some x => return some x
    | none => note s!"{tag}: `{k}=\"{v}\"` (a percentage or unit) not understood, ignored"
              return none

/-- The closed contour of a rectangle, with rounded corners when `rx, ry > 0`. -/
def rectContour (x y w h rx ry : Rat) : Contour :=
  if rx = 0 ∨ ry = 0 then ⟨(x, y), [.line (x + w, y), .line (x + w, y + h), .line (x, y + h)], true⟩
  else
    let a (p : Pt) : Seg := .arc rx ry 0 false true p
    ⟨(x + rx, y), [.line (x + w - rx, y), a (x + w, y + ry), .line (x + w, y + h - ry),
      a (x + w - rx, y + h), .line (x + rx, y + h), a (x, y + h - ry), .line (x, y + ry),
      a (x + rx, y)], true⟩

/-- The closed contour of an ellipse: two half arcs in the positive direction from the right. -/
def ellipseContour (cx cy rx ry : Rat) : Contour :=
  ⟨(cx + rx, cy), [.arc rx ry 0 false true (cx - rx, cy), .arc rx ry 0 false true (cx + rx, cy)],
    true⟩

/-- The contours an element draws. -/
def contours (tag : String) (attrs : List (String × String)) : M (List Contour) := do
  match tag with
  | "path" =>
    let (cs, err) := pathData ((attrs.lookup "d").getD "")
    if let some e := err then note s!"path: {e}; drawn up to the error"
    return cs
  | "rect" =>
    let x ← len tag attrs "x"; let y ← len tag attrs "y"
    let w ← len tag attrs "width"; let h ← len tag attrs "height"
    if w ≤ 0 ∨ h ≤ 0 then return []
    let rx? ← len? tag attrs "rx"; let ry? ← len? tag attrs "ry"
    let (rx, ry) := match rx?, ry? with
      | some a, some b => (a, b) | some a, none => (a, a) | none, some b => (b, b)
      | none, none => (0, 0)
    return [rectContour x y w h (max 0 (min rx (w / 2))) (max 0 (min ry (h / 2)))]
  | "circle" =>
    let r ← len tag attrs "r"
    if r ≤ 0 then return []
    return [ellipseContour (← len tag attrs "cx") (← len tag attrs "cy") r r]
  | "ellipse" =>
    let rx? ← len? tag attrs "rx"; let ry? ← len? tag attrs "ry"
    let (rx, ry) := match rx?, ry? with
      | some a, some b => (a, b) | some a, none => (a, a) | none, some b => (b, b)
      | none, none => (0, 0)
    if rx ≤ 0 ∨ ry ≤ 0 then return []
    return [ellipseContour (← len tag attrs "cx") (← len tag attrs "cy") rx ry]
  | "line" =>
    return [⟨(← len tag attrs "x1", ← len tag attrs "y1"),
      [.line (← len tag attrs "x2", ← len tag attrs "y2")], false⟩]
  | "polyline" | "polygon" =>
    match points? ((attrs.lookup "points").getD "") with
    | none => note s!"{tag}: malformed `points`, not drawn"; return []
    | some (ps, odd) =>
      if odd then note s!"{tag}: odd number of coordinates in `points`, the last dropped"
      match ps with
      | [] => return []
      | p :: rest => return [⟨p, rest.map Seg.line, tag == "polygon"⟩]
  | _ => return []

/-- The shape an element draws with its properties. (A fill applies to every element, open
ones filled as if closed; a line's fill covers nothing.) -/
def shape (tag : String) (p : Props) (cs : List Contour) (id? : Option String) : Shape :=
  let paint (c : Color) (a : Rat) : Paint :=
    ⟨if c == .current then p.color else c, a * p.opacity⟩
  { contours := cs, xf := p.xf, fillRule := p.fillRule,
    fill := if p.visible then p.fill.map (paint · p.fillOpacity) else none,
    stroke := if p.visible && p.strokeWidth > 0 then p.stroke.map fun c =>
      { paint := paint c p.strokeOpacity, width := p.strokeWidth, cap := p.cap, join := p.join,
        miterLimit := p.miterLimit, dashes := p.dashes, dashOffset := p.dashOffset } else none,
    source := match id? with | some i => s!"{tag}#{i}" | none => tag }

/-- Elements skipped without a note: they draw nothing. -/
def silent : List String := ["title", "desc", "metadata", "sodipodi:namedview"]

/-- Walk an element and its children, collecting shapes in paint order. -/
partial def walk (active : List String) (depth : Nat) (p : Props) (x : Xml) : M (Array Shape) := do
  match x with
  | .text _ => return #[]
  | .elem name attrs children =>
    if (← get).remaining == 0 then
      note "SVG expansion budget exhausted; remaining elements skipped"
      return #[]
    modify fun c => {c with remaining := c.remaining - 1}
    let tag := Xml.localName name
    if tag ∈ silent then return #[]
    if depth > 64 then note "elements nested deeper than 64 levels skipped"; return #[]
    let (p, hidden, decls) ← props tag p attrs
    if hidden then return #[]
    match tag with
    | "svg" | "g" | "a" | "switch" =>
      if tag == "svg" && depth > 0 then
        note "nested `svg` drawn as a group (its viewport and clipping are not modelled)"
      if tag == "switch" then note "`switch` drawn as a group (every child is drawn)"
      if p.opacity < 1 && (children.filter fun c => match c with | .elem .. => true | _ => false).length > 1 then
        note s!"{tag}: group opacity applied to each child separately (overlaps differ)"
      let mut out := #[]
      for c in children do
        if (← get).remaining == 0 then
          note "SVG expansion budget exhausted; remaining elements skipped"
          break
        out := out ++ (← walk active (depth + 1) p c)
      return out
    | "path" | "rect" | "circle" | "ellipse" | "line" | "polyline" | "polygon" =>
      let cs ← contours tag decls
      let s := shape tag p cs (attrs.lookup "id")
      if p.opacity < 1 && s.fill.isSome && s.stroke.isSome then
        note s!"{tag}: element opacity applied to fill and stroke separately (overlaps differ)"
      return if cs.isEmpty then #[] else #[s]
    | "use" =>
      let href := (attrs.lookup "href" <|> attrs.lookup "xlink:href").getD ""
      if !href.startsWith "#" then note s!"use: external reference `{href}` skipped"; return #[]
      if href ∈ active then note s!"use: cyclic reference `{href}` skipped"; return #[]
      match (← get).ids.lookup (href.drop 1).toString with
      | none => note s!"use: `{href}` not found, skipped"; return #[]
      | some target =>
        if Xml.localName target.name == "symbol" then
          note "use: a `symbol` (with its own viewport) skipped"; return #[]
        let tx ← len tag decls "x"; let ty ← len tag decls "y"
        let p := if tx = 0 ∧ ty = 0 then p else { p with xf := p.xf ++ [.matrix 1 0 0 1 tx ty] }
        walk (href :: active) (depth + 1) p target
    | "defs" | "symbol" | "clipPath" | "mask" | "pattern" | "marker" | "linearGradient"
    | "radialGradient" | "filter" | "font" | "font-face" =>
      -- Definitions draw nothing by themselves; note only those that something might use.
      if tag ∈ ["clipPath", "mask", "pattern", "marker", "linearGradient", "radialGradient",
          "filter"] then note s!"`{tag}` definitions not modelled"
      return #[]
    | "style" => note "`<style>` sheet not modelled (only attributes and inline `style`)"
                 return #[]
    | _ => note s!"`{tag}` elements not modelled, skipped"; return #[]

/-- Every element with an `id`. -/
partial def collectIds (x : Xml) : List (String × Xml) :=
  match x with
  | .text _ => []
  | .elem _ attrs cs =>
    (match attrs.lookup "id" with | some i => [(i, x)] | none => []) ++ cs.flatMap collectIds

end Svg

open Svg

/-- **An SVG document as an icon**, with notes on what it does not model. -/
def Icon.parseSvg (s : String) : Except String Imported := do
  let root ← Xml.parse s
  if Xml.localName root.name != "svg" then throw s!"the root element is `{root.name}`, not `svg`"
  let (vb, vbNote) : (Rat × Rat × Rat × Rat) × Option String :=
    match (root.attr? "viewBox").bind numbers? with
    | some [x, y, w, h] =>
      if w > 0 ∧ h > 0 then ((x, y, w, h), none) else ((0, 0, 0, 0), some "empty `viewBox`")
    | some _ | none =>
      match (root.attr? "width").bind length?, (root.attr? "height").bind length? with
      | some w, some h => ((0, 0, w, h), none)
      | _, _ => ((0, 0, 100, 100), some "no `viewBox` or size: the view box 0 0 100 100 assumed")
  let par := ((root.attr? "preserveAspectRatio").getD "xMidYMid meet").trimAscii.toString
  let (shapes, ctx) := (walk [] 0 {} root).run { ids := collectIds root }
  let notes := ctx.notes.toList ++ vbNote.toList ++
    (if par == "xMidYMid meet" || par == "xMidYMid" then []
     else [s!"`preserveAspectRatio=\"{par}\"` not modelled: drawn centred and fitted"])
  return ⟨⟨vb, shapes.toList⟩, notes⟩

/-- An SVG document as an icon (panics on malformed XML; notes are dropped). -/
def Icon.ofSvg! (s : String) : Icon :=
  match Icon.parseSvg s with
  | .ok i => i.icon
  | .error e => panic! e

/-- **A shape from SVG path data**, filled in the ink colour unless told otherwise (panics on
malformed path data). For shapes that `decide` should see through, write the contours with
`path%` instead. -/
def Shape.ofPath! (d : String) (fill : Option Paint := some {}) (stroke : Option Stroke := none)
    (fillRule : FillRule := .nonzero) : Shape :=
  match Svg.pathData d with
  | (cs, none) => { contours := cs, fill, stroke, fillRule }
  | (_, some e) => panic! e

/-- **Read an SVG file as an icon.** -/
def Icon.readSvg (path : System.FilePath) : IO Imported := do
  match Icon.parseSvg (← IO.FS.readFile path) with
  | .ok i => return i
  | .error e => throw (IO.userError s!"{path}: {e}")

end Ink
