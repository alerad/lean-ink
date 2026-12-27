import Ink.Graphics.Basic
import Ink.Graphics.Base
import Ink.Core.Decimal

namespace Ink
open Svg

inductive Svg.NumberPolicy
  | exact
  | rounded (digits : Nat)

private def decimal (q : Rat) :=
  match Decimal.exact? q with
  | some s => s
  | none => Decimal.rounded 12 q

/-! ## Scaling -/

/-- Scale a segment's coordinates by `k`. -/
def Seg.scale (k : Rat) : Seg → Seg
  | .line p => .line (k * p.1, k * p.2)
  | .quad c p => .quad (k * c.1, k * c.2) (k * p.1, k * p.2)
  | .cubic c d p => .cubic (k * c.1, k * c.2) (k * d.1, k * d.2) (k * p.1, k * p.2)
  | .arc rx ry r l s p => .arc (k * rx) (k * ry) r l s (k * p.1, k * p.2)

/-- Scale a transform's translations by `k` (the conjugate of the transform by scaling). -/
def Xform.scale (k : Rat) : Xform → Xform
  | .matrix a b c d e f => .matrix a b c d (k * e) (k * f)
  | .rotate deg cx cy => .rotate deg (k * cx) (k * cy)
  | x => x

/-- Scale a contour's coordinates by `k`. -/
def Contour.scale (k : Rat) (c : Contour) : Contour :=
  { c with start := (k * c.start.1, k * c.start.2), segs := c.segs.map (Seg.scale k) }

/-- Scale a stroke's lengths by `k`. -/
def Stroke.scale (k : Rat) (st : Stroke) : Stroke :=
  { st with width := k * st.width, dashes := st.dashes.map (fun d => k * d),
            dashOffset := k * st.dashOffset }

/-- **Scale an icon by `k`**: its view box, geometry, stroke widths and dashes. -/
def Icon.scale (k : Rat) (i : Icon) : Icon :=
  let (x, y, w, h) := i.viewBox
  ⟨(k * x, k * y, k * w, k * h), i.shapes.map fun s =>
    { s with contours := s.contours.map (Contour.scale k), xf := s.xf.map (Xform.scale k),
             stroke := s.stroke.map (Stroke.scale k) }⟩

/-- Scalable lengths of a segment. -/
def Seg.rats : Seg → List Rat
  | .line p => [p.1, p.2]
  | .quad c p => [c.1, c.2, p.1, p.2]
  | .cubic c d p => [c.1, c.2, d.1, d.2, p.1, p.2]
  | .arc rx ry _ _ _ p => [rx, ry, p.1, p.2]

/-- Scalable lengths of a transform. -/
def Xform.rats : Xform → List Rat
  | .matrix _ _ _ _ e f => [e, f]
  | .rotate _ cx cy => [cx, cy]
  | .skewX _ | .skewY _ => []

/-- The least scale making every length of the icon a terminating decimal. -/
def Icon.decimalScale (i : Icon) : Nat :=
  let (x, y, w, h) := i.viewBox
  let rs := [x, y, w, h] ++ i.shapes.flatMap fun s =>
    s.contours.flatMap (fun c => [c.start.1, c.start.2] ++ c.segs.flatMap Seg.rats) ++
    s.xf.flatMap Xform.rats ++
    (s.stroke.map fun st => [st.width, st.dashOffset] ++
      st.dashes).getD []
  rs.foldl (fun L q => Nat.lcm L (Decimal.scale q)) 1

/-! ## SVG -/

/-- A point in path data. -/
def ptStr (decimal : Rat → String) (p : Pt) : String := s!"{decimal p.1} {decimal p.2}"

/-- **Path data of contours**, absolute commands. -/
def Contour.pathData (decimal : Rat → String) (cs : List Contour) : String :=
  " ".intercalate <| cs.map fun c =>
    " ".intercalate (s!"M {ptStr decimal c.start}" :: c.segs.map (fun
      | .line p => s!"L {ptStr decimal p}"
      | .quad q p => s!"Q {ptStr decimal q} {ptStr decimal p}"
      | .cubic q r p => s!"C {ptStr decimal q} {ptStr decimal r} {ptStr decimal p}"
      | .arc rx ry r l s p =>
        s!"A {decimal rx} {decimal ry} {decimal r} {if l then 1 else 0} {if s then 1 else 0} {ptStr decimal p}") ++
      (if c.closed then ["Z"] else []))

/-- A transform list as an SVG attribute value. -/
def Xform.attr (decimal : Rat → String) (xs : List Xform) : String :=
  " ".intercalate <| xs.map fun
    | .matrix a b c d e f =>
      s!"matrix({decimal a} {decimal b} {decimal c} {decimal d} {decimal e} {decimal f})"
    | .rotate deg cx cy => s!"rotate({decimal deg} {decimal cx} {decimal cy})"
    | .skewX deg => s!"skewX({decimal deg})"
    | .skewY deg => s!"skewY({decimal deg})"

/-- Two hexadecimal digits. -/
def hex2 (n : Nat) : String :=
  let d (k : Nat) : Char := "0123456789abcdef".toList[k % 16]!
  String.ofList [d (n / 16), d n]

/-- A colour as SVG, `currentColor` as `ink`. -/
def Color.svg (ink : String) : Color → String
  | .current => ink
  | .rgb r g b => s!"#{hex2 r}{hex2 g}{hex2 b}"

/-- **A shape as an SVG `path` element.** -/
def Shape.svgNode (decimal : Rat → String) (ink : String) (s : Shape) : Xml :=
  let fill := match s.fill with
    | none => [("fill", "none")]
    | some p => [("fill", p.color.svg ink)] ++
        (if p.opacity == 1 then [] else [("fill-opacity", decimal p.opacity)]) ++
        [("fill-rule", match s.fillRule with | .nonzero => "nonzero" | .evenodd => "evenodd")]
  let stroke := match s.stroke with
    | none => [("stroke", "none")]
    | some st =>
      [("stroke", st.paint.color.svg ink), ("stroke-width", decimal st.width),
       ("stroke-linecap", match st.cap with | .butt => "butt" | .round => "round" | .square => "square"),
       ("stroke-linejoin", match st.join with | .miter => "miter" | .round => "round" | .bevel => "bevel"),
       ("stroke-miterlimit", decimal st.miterLimit)] ++
      (if st.paint.opacity == 1 then [] else [("stroke-opacity", decimal st.paint.opacity)]) ++
      (if st.dashes.isEmpty then [] else
        [("stroke-dasharray", " ".intercalate (st.dashes.map decimal)),
         ("stroke-dashoffset", decimal st.dashOffset)])
  .elem "path" ([("d", Contour.pathData decimal s.contours)] ++
    (if s.xf.isEmpty then [] else [("transform", Xform.attr decimal s.xf)]) ++ fill ++ stroke) []

/-- **An icon as an `<svg>` element** of the given pixel size, rescaling lengths by default,
rounding nonterminating unitless fields, `currentColor` drawn as `ink`. -/
def Icon.svgNodeWith (i : Icon) (w h : Nat) (ink : String) (paper : Option String)
    (decorate : Nat → Xml → Xml) (precision : Option Nat := none) : Xml :=
  let decimal := precision.map Decimal.rounded |>.getD decimal
  let L := if precision.isSome then 1 else i.decimalScale
  let i := if L == 1 then i else i.scale L
  let (x, y, vw, vh) := i.viewBox
  let bg := match paper with
    | some c => [Xml.elem "rect" [("x", decimal x), ("y", decimal y), ("width", decimal vw),
        ("height", decimal vh), ("fill", c)] []]
    | none => []
  .elem "svg" [("width", toString w), ("height", toString h),
    ("viewBox", s!"{decimal x} {decimal y} {decimal vw} {decimal vh}")]
    (bg ++ i.shapes.zipIdx.map fun (sh,j) => decorate j (sh.svgNode decimal ink))

def Icon.svgNode (i : Icon) (w h : Nat) (ink : String) (paper : Option String) :=
  i.svgNodeWith w h ink paper fun _ node => node

/-- **An icon as a standalone SVG document**, `currentColor` kept for the page to set. -/
private def Icon.documentText (i : Icon) (precision : Option Nat) : String :=
  let (_, _, vw, vh) := i.viewBox
  document (i.svgNodeWith (max 1 (ratToFloat vw).ceil.toUInt64.toNat)
    (max 1 (ratToFloat vh).ceil.toUInt64.toNat) "currentColor" none (fun _ node => node) precision)

def Icon.toSvgText (i : Icon) := i.documentText none

/-- Scaling cannot change linear coefficients, angles, miter limits or opacities. -/
def Icon.toSvgExact (i : Icon) : Except String String := do
  let (_,_,w,h) := i.viewBox
  if w ≤ 0 || h ≤ 0 then throw "nonpositive SVG viewBox"
  for s in i.shapes do
    let fields := s.xf.flatMap (fun
      | .matrix a b c d _ _ => [a,b,c,d]
      | .rotate d .. | .skewX d | .skewY d => [d]) ++
      s.contours.flatMap (fun c => c.segs.filterMap fun
        | .arc _ _ r .. => some r
        | _ => none) ++
      (s.fill.map (·.opacity)).toList ++
      (s.stroke.map fun st => [st.miterLimit, st.paint.opacity]).getD []
    for q in fields do
      unless Decimal.terminates q do throw s!"nonterminating SVG coefficient, angle or paint: {q}"
  return i.toSvgText

def Icon.exportSvg (i : Icon) : Svg.NumberPolicy → Except String String
  | .exact => i.toSvgExact
  | .rounded digits => do
    let (_,_,w,h) := i.viewBox
    if w ≤ 0 || h ≤ 0 || Decimal.rounded digits w == "0" || Decimal.rounded digits h == "0" then
      throw "invalid or rounded-away viewBox"
    return i.documentText (some digits)
end Ink
