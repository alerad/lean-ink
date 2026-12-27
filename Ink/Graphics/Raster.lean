import Ink.Core.Affine
import Ink.Graphics.Basic
import Ink.Graphics.Grey

/-!
# Icons as pixels

Story: `Ink.Graphics`.

Floating point is used only here; icons stay exact. Paths are flattened to polylines within a
fixed fraction of a pixel, fills are scan-converted with the nonzero or even-odd rule, and
strokes are built as polygons (one quadrilateral per chord, joins and caps as SVG defines them)
whose union is scan-converted. Each shape paints its fill, then its stroke, with its opacity.

* `F2`, `Affine2 Float`, `Affine2.ofXform`, `Affine2.ofList`: points and affine maps in floating point.
* `arcCenter`: SVG's endpoint-to-centre conversion of an arc (radii scaled up when too small).
* `flattenContour`: a contour as a polyline, with the vertices where segments meet marked.
* `coverage`: anti-aliased coverage of a set of edges under a fill rule (`subRows` samples per
  pixel row, exact horizontal coverage).
* `strokePolys`, `dash`: the polygons of a stroke; dashing a polyline.
* `Icon.render`, `iconBitmap`: an icon as grey pixels, fitted and centred in the style's size.
-/

namespace Ink
namespace Raster

/-- A point in floating point. -/
abbrev F2 := Float × Float

/-- `π`. -/
def fpi : Float := 3.141592653589793

end Raster
open Raster
namespace Affine2

/-- An SVG transform in floating point. -/
def ofXform : Xform → Affine2 Float
  | .matrix a b c d e f => (ofSvgMatrix a b c d e f).map ratToFloat
  | .rotate deg cx cy =>
    let t := ratToFloat deg * fpi / 180
    let (co, si) := (Float.cos t, Float.sin t)
    let (x, y) := (ratToFloat cx, ratToFloat cy)
    ⟨co, -si, si, co, x - co * x + si * y, y - si * x - co * y⟩
  | .skewX deg => { id with b := Float.tan (ratToFloat deg * fpi / 180) }
  | .skewY deg => { id with c := Float.tan (ratToFloat deg * fpi / 180) }

/-- A transform list, outermost first. -/
def ofList (xs : List Xform) : Affine2 Float := xs.foldl (fun m x => m.comp (ofXform x)) id

/-- An upper bound of how much the map stretches lengths. -/
def stretch (m : Affine2 Float) : Float := Float.sqrt (m.a * m.a + m.b * m.b + m.c * m.c + m.d * m.d)

end Affine2
namespace Raster

/-- A rational point in floating point. -/
def ptF (p : Pt) : F2 := (ratToFloat p.1, ratToFloat p.2)

/-! ## Arcs -/

/-- The angle from `u` to `v`, in `(−π, π]`. -/
def angleBetween (u v : F2) : Float :=
  Float.atan2 (u.1 * v.2 - u.2 * v.1) (u.1 * v.1 + u.2 * v.2)

/-- **SVG's endpoint-to-centre conversion** (SVG 2, appendix B.2.4): from `p` to `q` with radii
`rx ry`, the `x` axis turned by `deg` degrees and the two flags, the centre, the (possibly
enlarged) radii, the cosine and sine of the turn, the start angle and the swept angle. `none`
when the arc is a straight line (a zero radius); the caller skips arcs with `p = q`. -/
def arcCenter (p q : F2) (rx ry deg : Float) (large sweep : Bool) :
    Option (F2 × Float × Float × Float × Float × Float × Float) :=
  let rx := rx.abs
  let ry := ry.abs
  if rx == 0 || ry == 0 then none else
  let t := deg * fpi / 180
  let (co, si) := (Float.cos t, Float.sin t)
  let (dx, dy) := ((p.1 - q.1) / 2, (p.2 - q.2) / 2)
  let x1 := co * dx + si * dy
  let y1 := -si * dx + co * dy
  let lam := x1 * x1 / (rx * rx) + y1 * y1 / (ry * ry)
  let (rx, ry) := if lam > 1 then (rx * Float.sqrt lam, ry * Float.sqrt lam) else (rx, ry)
  let num := rx * rx * ry * ry - rx * rx * y1 * y1 - ry * ry * x1 * x1
  let den := rx * rx * y1 * y1 + ry * ry * x1 * x1
  let k := Float.sqrt (max 0 (num / den)) * (if large == sweep then -1 else 1)
  let cx1 := k * rx * y1 / ry
  let cy1 := -k * ry * x1 / rx
  let c : F2 := (co * cx1 - si * cy1 + (p.1 + q.1) / 2, si * cx1 + co * cy1 + (p.2 + q.2) / 2)
  let u : F2 := ((x1 - cx1) / rx, (y1 - cy1) / ry)
  let v : F2 := ((-x1 - cx1) / rx, (-y1 - cy1) / ry)
  let θ := angleBetween (1, 0) u
  let Δ := angleBetween u v
  let Δ := if !sweep && Δ > 0 then Δ - 2 * fpi else if sweep && Δ < 0 then Δ + 2 * fpi else Δ
  some (c, rx, ry, co, si, θ, Δ)

/-! ## Flattening -/

/-- A flattened contour: points, whether each is where two segments meet (a corner, where the
join applies), and whether it is closed. -/
structure Poly where
  pts : Array F2
  corner : Array Bool
  closed : Bool
  deriving Inhabited

/-- The distance between points. -/
def dist (p q : F2) : Float := Float.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The number of chords for a curve with this second-difference bound (Wang's formula). -/
def wang (deg : Float) (m tol : Float) : Nat :=
  let n := Float.sqrt (deg * (deg - 1) / 8 * m / tol)
  max 1 (min 2048 n.ceil.toUInt64.toNat)

/-- The points of a segment after its start `p`, within `tol` of the curve. -/
def flattenSeg (tol : Float) (p : F2) : Seg → Array F2
  | .line q => #[ptF q]
  | .quad c q =>
    let (c, q) := (ptF c, ptF q)
    let m := dist (0, 0) (p.1 - 2 * c.1 + q.1, p.2 - 2 * c.2 + q.2)
    let n := wang 2 m tol
    (List.range n).toArray.map fun i =>
      if i + 1 == n then q else
      let t := (i + 1).toFloat / n.toFloat
      let u := 1 - t
      (u * u * p.1 + 2 * u * t * c.1 + t * t * q.1, u * u * p.2 + 2 * u * t * c.2 + t * t * q.2)
  | .cubic c₁ c₂ q =>
    let (c₁, c₂, q) := (ptF c₁, ptF c₂, ptF q)
    let m := max (dist (0, 0) (p.1 - 2 * c₁.1 + c₂.1, p.2 - 2 * c₁.2 + c₂.2))
      (dist (0, 0) (c₁.1 - 2 * c₂.1 + q.1, c₁.2 - 2 * c₂.2 + q.2))
    let n := wang 3 m tol
    (List.range n).toArray.map fun i =>
      if i + 1 == n then q else
      let t := (i + 1).toFloat / n.toFloat
      let u := 1 - t
      let (a, b, d, e) := (u * u * u, 3 * t * u * u, 3 * t * t * u, t * t * t)
      (a * p.1 + b * c₁.1 + d * c₂.1 + e * q.1, a * p.2 + b * c₁.2 + d * c₂.2 + e * q.2)
  | .arc rx ry rot large sweep q =>
    let q := ptF q
    if p == q then #[] else
    match arcCenter p q (ratToFloat rx) (ratToFloat ry) (ratToFloat rot) large sweep with
    | none => #[q]
    | some (c, rx, ry, co, si, θ, Δ) =>
      let r := max rx ry
      let step := Float.sqrt (8 * tol / r)
      let n := max 1 (min 4096 ((Δ.abs / (min step 0.5)).ceil.toUInt64.toNat))
      (List.range n).toArray.map fun i =>
        if i + 1 == n then q else
        let a := θ + Δ * (i + 1).toFloat / n.toFloat
        let (x, y) := (rx * Float.cos a, ry * Float.sin a)
        (c.1 + co * x - si * y, c.2 + si * x + co * y)

/-- **A contour as a polyline**, within `tol` (in the contour's units); a closed contour gets its
closing line. -/
def flattenContour (tol : Float) (k : Contour) : Poly := Id.run do
  let mut pts := #[ptF k.start]
  let mut corner := #[true]
  for s in k.segs do
    let p := pts.back!
    let qs := flattenSeg tol p s
    for i in [0:qs.size] do
      pts := pts.push qs[i]!
      corner := corner.push (i + 1 == qs.size)
  if k.closed && pts.size > 1 && pts.back! != pts[0]! then
    pts := pts.push pts[0]!
    corner := corner.push true
  return ⟨pts, corner, k.closed⟩

/-! ## Scan conversion -/

/-- An edge between two points. -/
abbrev Edge := F2 × F2

/-- Sub-rows sampled per pixel row. -/
def subRows : Nat := 16

/-- Add `[xa, xb)` with weight `w` to a row of coverage. -/
def addSpan (acc : FloatArray) (xa xb w : Float) : FloatArray := Id.run do
  let W := acc.size.toFloat
  let xa := max 0 (min W xa)
  let xb := max 0 (min W xb)
  if xb ≤ xa then return acc
  let ia := xa.floor.toUInt64.toNat
  let ib := xb.floor.toUInt64.toNat
  let mut acc := acc
  if ia == ib then
    if ia < acc.size then acc := acc.set! ia (acc[ia]! + (xb - xa) * w)
    return acc
  acc := acc.set! ia (acc[ia]! + (ia.toFloat + 1 - xa) * w)
  for i in [ia + 1:ib] do acc := acc.set! i (acc[i]! + w)
  if ib < acc.size then acc := acc.set! ib (acc[ib]! + (xb - ib.toFloat) * w)
  return acc

/-- **Coverage of the region bounded by `edges`** in a `w × h` image, in `[0, 1]` per pixel,
row-major: `subRows` sample rows per pixel row, exact horizontal coverage on each. -/
def coverage (w h : Nat) (edges : Array Edge) (rule : FillRule) : FloatArray := Id.run do
  let mut buckets : Array (Array Nat) := Array.replicate h #[]
  for i in [0:edges.size] do
    let (p, q) := edges[i]!
    if p.2 == q.2 then continue
    let ya := min p.2 q.2
    let yb := max p.2 q.2
    if yb ≤ 0 || ya ≥ h.toFloat then continue
    let r0 := (max 0 ya).floor.toUInt64.toNat
    let r1 := min (h - 1) (yb.floor.toUInt64.toNat)
    for r in [r0:r1 + 1] do
      buckets := buckets.modify r (·.push i)
  let mut out := FloatArray.mk (Array.replicate (w * h) 0)
  let wt := 1 / subRows.toFloat
  for row in [0:h] do
    let bucket := buckets[row]!
    if bucket.isEmpty then continue
    let mut acc := FloatArray.mk (Array.replicate w 0)
    for s in [0:subRows] do
      let y := row.toFloat + (s.toFloat + 0.5) / subRows.toFloat
      let mut xs : Array (Float × Int) := #[]
      for i in bucket do
        let (p, q) := edges[i]!
        let (lo, hi, dir) := if p.2 < q.2 then (p, q, (1 : Int)) else (q, p, -1)
        if lo.2 ≤ y && y < hi.2 then
          xs := xs.push (lo.1 + (y - lo.2) * (hi.1 - lo.1) / (hi.2 - lo.2), dir)
      if xs.isEmpty then continue
      xs := xs.qsort (fun a b => a.1 < b.1)
      let mut wind : Int := 0
      let mut start := 0.0
      for (x, dir) in xs do
        let inside := match rule with | .nonzero => wind != 0 | .evenodd => wind % 2 != 0
        wind := wind + dir
        let inside' := match rule with | .nonzero => wind != 0 | .evenodd => wind % 2 != 0
        if !inside && inside' then start := x
        else if inside && !inside' then acc := addSpan acc start x wt
    for x in [0:w] do
      out := out.set! (row * w + x) (min 1 acc[x]!)
  return out

/-! ## Strokes -/

/-- The unit vector from `p` to `q` (zero when they coincide). -/
def dir (p q : F2) : F2 :=
  let l := dist p q
  if l == 0 then (0, 0) else ((q.1 - p.1) / l, (q.2 - p.2) / l)

/-- A regular polygon approximating the disc of radius `r` about `c`, within `tol`. -/
def disc (c : F2) (r tol : Float) : Array F2 :=
  let n := max 8 (min 256 ((2 * fpi / Float.sqrt (8 * tol / r)).ceil.toUInt64.toNat))
  (List.range n).toArray.map fun i =>
    let a := 2 * fpi * i.toFloat / n.toFloat
    (c.1 + r * Float.cos a, c.2 + r * Float.sin a)

/-- The join at `p` between the directions `d₀` (in) and `d₁` (out), half width `h`. -/
def joinPoly (j : Join) (limit h tol : Float) (p d₀ d₁ : F2) : Array (Array F2) :=
  let cross := d₀.1 * d₁.2 - d₀.2 * d₁.1
  let dot := d₀.1 * d₁.1 + d₀.2 * d₁.2
  if cross.abs < 1e-9 && dot > 0 then #[] else
  let s := if cross > 0 then -1 else 1
  let n₀ : F2 := (-d₀.2 * s * h, d₀.1 * s * h)
  let n₁ : F2 := (-d₁.2 * s * h, d₁.1 * s * h)
  let a : F2 := (p.1 + n₀.1, p.2 + n₀.2)
  let b : F2 := (p.1 + n₁.1, p.2 + n₁.2)
  let bevel := #[#[p, a, b]]
  match j with
  | .round => #[disc p h tol]
  | .bevel => bevel
  | .miter =>
    let sinHalf := Float.sqrt (max 0 ((1 + dot) / 2))
    if sinHalf < 1e-9 || 1 / sinHalf > limit then bevel else
    let m := dir (0, 0) (n₀.1 + n₁.1, n₀.2 + n₁.2)
    let l := h / sinHalf
    #[#[p, a, (p.1 + m.1 * l, p.2 + m.2 * l), b]]

/-- Drop consecutive repeated points (keeping corner marks). -/
def Poly.dedup (P : Poly) : Poly := Id.run do
  let mut pts : Array F2 := #[]
  let mut corner : Array Bool := #[]
  for i in [0:P.pts.size] do
    let p := P.pts[i]!
    if pts.size > 0 && dist pts.back! p < 1e-12 then
      corner := corner.set! (corner.size - 1) (corner.back! || P.corner[i]!)
    else
      pts := pts.push p
      corner := corner.push P.corner[i]!
  return ⟨pts, corner, P.closed⟩

/-- **The polygons of a stroke** of a polyline: a quadrilateral per chord, a join at every vertex
(the declared join where segments meet, a bevel inside flattened curves), and caps at the ends of
an open polyline. Their union is the stroke. -/
def strokePolys (st : Stroke) (tol : Float) (P : Poly) : Array (Array F2) := Id.run do
  let P := P.dedup
  let h := ratToFloat st.width / 2
  if h ≤ 0 || P.pts.isEmpty then return #[]
  let pts := P.pts
  let n := pts.size
  if n == 1 then
    let p := pts[0]!
    return match st.cap with
      | .round => #[disc p h tol]
      | .square => #[#[(p.1 - h, p.2 - h), (p.1 + h, p.2 - h), (p.1 + h, p.2 + h), (p.1 - h, p.2 + h)]]
      | .butt => #[]
  let mut out : Array (Array F2) := #[]
  let limit := ratToFloat st.miterLimit
  for i in [0:n - 1] do
    let (p, q) := (pts[i]!, pts[i + 1]!)
    let d := dir p q
    let (nx, ny) := (-d.2 * h, d.1 * h)
    out := out.push #[(p.1 + nx, p.2 + ny), (q.1 + nx, q.2 + ny), (q.1 - nx, q.2 - ny),
      (p.1 - nx, p.2 - ny)]
  let closedLoop := P.closed && dist pts[0]! pts[n - 1]! < 1e-12
  for i in [1:n - 1] do
    let j := if P.corner[i]! then st.join else .bevel
    out := out ++ joinPoly j limit h tol pts[i]! (dir pts[i - 1]! pts[i]!) (dir pts[i]! pts[i + 1]!)
  if closedLoop && n > 2 then
    out := out ++ joinPoly st.join limit h tol pts[0]! (dir pts[n - 2]! pts[n - 1]!)
      (dir pts[0]! pts[1]!)
  else
    let cap (p d : F2) : Array (Array F2) :=
      match st.cap with
      | .butt => #[]
      | .round => #[disc p h tol]
      | .square =>
        let (nx, ny) := (-d.2 * h, d.1 * h)
        let e : F2 := (p.1 + d.1 * h, p.2 + d.2 * h)
        #[#[(p.1 + nx, p.2 + ny), (e.1 + nx, e.2 + ny), (e.1 - nx, e.2 - ny), (p.1 - nx, p.2 - ny)]]
    let d₀ := dir pts[1]! pts[0]!
    let d₁ := dir pts[n - 2]! pts[n - 1]!
    out := out ++ cap pts[0]! d₀ ++ cap pts[n - 1]! d₁
  return out

/-- **Dash a polyline**: the pieces under the "on" lengths of the pattern, starting `offset`
into it. A zero-length dash is a single point (drawn by round and square caps). -/
def dash (pattern : Array Float) (offset : Float) (P : Poly) : Array Poly := Id.run do
  let pattern := if pattern.size % 2 == 1 then pattern ++ pattern else pattern
  let total := pattern.foldl (· + ·) 0
  if total ≤ 0 || P.pts.size < 2 then return #[P]
  let mut off := offset - (offset / total).floor * total
  let mut k := 0
  while off ≥ pattern[k]! do
    off := off - pattern[k]!
    k := (k + 1) % pattern.size
  -- `left` is what remains of entry `k`; entries at even positions are "on".
  let mut left := pattern[k]! - off
  let mut out : Array Poly := #[]
  let mut cur : Array F2 := if k % 2 == 0 then #[P.pts[0]!] else #[]
  let mut cor : Array Bool := if k % 2 == 0 then #[false] else #[]
  for i in [0:P.pts.size - 1] do
    let mut p := P.pts[i]!
    let q := P.pts[i + 1]!
    let mut rest := dist p q
    let d := dir p q
    while left ≤ rest do
      let m : F2 := (p.1 + d.1 * left, p.2 + d.2 * left)
      if k % 2 == 0 then
        out := out.push ⟨cur.push m, cor.push false, false⟩
        cur := #[]; cor := #[]
      else
        cur := #[m]; cor := #[false]
      rest := rest - left
      p := m
      k := (k + 1) % pattern.size
      left := pattern[k]!
      if pattern.all (· == 0) then break
    left := left - rest
    if k % 2 == 0 then
      cur := cur.push q
      cor := cor.push P.corner[i + 1]!
  if k % 2 == 0 && cur.size > 0 then out := out.push ⟨cur, cor, false⟩
  return out

/-! ## Painting -/

/-- Edges of polygons in pixel space, each turned counterclockwise so that their union is the
nonzero region. -/
def polyEdges (m : Affine2 Float) (polys : Array (Array F2)) : Array Edge := Id.run do
  let mut out := #[]
  for poly in polys do
    let q := poly.map m.apply
    if q.size < 3 then continue
    let area : Float := (List.range q.size).foldl (fun (s : Float) i =>
      let (a, b) := (q[i]!, q[(i + 1) % q.size]!)
      s + (a.1 * b.2 - b.1 * a.2)) 0
    if area.abs < 1e-12 then continue
    let q := if area < 0 then q.reverse else q
    for i in [0:q.size] do out := out.push (q[i]!, q[(i + 1) % q.size]!)
  return out

/-- Paint coverage onto a grey image. -/
def paint (img cov : FloatArray) (grey alpha : Float) : FloatArray := Id.run do
  let mut img := img
  for i in [0:img.size] do
    let a := alpha * cov[i]!
    if a > 0 then img := img.set! i (img[i]! + (grey - img[i]!) * a)
  return img

/-- Flattening tolerance, in pixels. -/
def pixelTol : Float := 0.1

end Raster

/-- The pixel size of an icon whose longer side is `size`, and the map from its view box. -/
def Icon.frame (i : Icon) (size : Nat) : Nat × Nat × Affine2 Float :=
  let (vx, vy, vw, vh) := i.viewBox
  let (vx, vy, vw, vh) := (ratToFloat vx, ratToFloat vy, ratToFloat vw, ratToFloat vh)
  let k := size.toFloat / max vw vh
  let w := max 1 (vw * k).round.toUInt64.toNat
  let h := max 1 (vh * k).round.toUInt64.toNat
  -- Centred, as SVG's default `xMidYMid meet` does when the pixel size rounds the aspect.
  let e := (w.toFloat - vw * k) / 2 - vx * k
  let f := (h.toFloat - vh * k) / 2 - vy * k
  (w, h, { Affine2.id with a := k, d := k, e, f })

def Raster.draw (w h : Nat) (view : Affine2 Float) (ink : Float) (image : FloatArray)
    (shapes : List Shape) : FloatArray := Id.run do
  let mut img := image
  for s in shapes do
    let m := view.comp (Affine2.ofList s.xf)
    let tol := pixelTol / max 1e-9 m.stretch
    let polys := s.contours.map (flattenContour tol)
    if let some f := s.fill then
      let edges := polys.foldl (fun acc P =>
        let q := P.pts.map m.apply
        if q.size < 2 then acc else
        acc ++ (List.range q.size).toArray.map fun j => (q[j]!, q[(j + 1) % q.size]!)) #[]
      img := paint img (coverage w h edges s.fillRule) (f.color.grey ink) (ratToFloat f.opacity)
    if let some st := s.stroke then
      let pieces := if st.dashes.isEmpty then polys.toArray else
        polys.toArray.flatMap (dash (st.dashes.map ratToFloat).toArray (ratToFloat st.dashOffset))
      let edges := polyEdges m (pieces.flatMap (strokePolys st tol))
      img := paint img (coverage w h edges .nonzero) (st.paint.color.grey ink)
        (ratToFloat st.paint.opacity)
  return img

def Raster.pixels (w h : Nat) (img : FloatArray) : Bitmap :=
  ⟨w, h, ⟨img.data.map fun v => (max 0 (min 255 (v * 255).round)).toUInt8⟩⟩

/-- **An icon as a grey image** (`0` ink, `1` paper), fitted to `size` pixels on its longer
side; `ink` is the grey of `currentColor`. -/
def Icon.render (i : Icon) (size : Nat) (ink : Float := 0) (paper : Float := 1) : Nat × Nat × FloatArray := Id.run do
  let (w, h, view) := i.frame size
  let img := FloatArray.mk (Array.replicate (w * h) paper)
  return (w, h, Raster.draw w h view ink img i.shapes)

def iconBitmap (s : Style) (i : Icon) : Bitmap :=
  match s.canvas with
  | none =>
    let (w,h,img) := i.render s.size (inkGrey s.ink) s.paperGrey
    Raster.pixels w h img
  | some ⟨w,h⟩ =>
    let (x,y,u,v) := i.viewBox
    let view := (Viewport.mk ⟨x,y,u,v⟩ ⟨0,0,w,h⟩ s.aspect).down
    Raster.pixels w h (Raster.draw w h (view.map ratToFloat) (inkGrey s.ink)
      (FloatArray.mk (Array.replicate (w*h) s.paperGrey)) i.shapes)
end Ink
