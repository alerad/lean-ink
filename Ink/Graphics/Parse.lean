import Ink.Core.Decimal
import Ink.Graphics.Basic

/-!
# Reading SVG attribute values exactly

Story: `Ink.Graphics`.

Every SVG number is a terminating decimal, so it is read as an exact rational.

* `Svg.number?`, `Svg.numbers?`, `Svg.length?`: numbers (`-1.5e-3`, `.5.5` as two numbers) and
  lists of them; lengths with a `px` unit.
* `Svg.pathData`: SVG path data to contours, following the SVG 2 grammar: all twenty commands,
  implicit repetition, relative coordinates made absolute, compact arc flags (`a1 1 0 011 1`).
  As SVG prescribes, a syntax error keeps everything before it and reports the error.
* `Svg.points?`: the `points` of a polyline or polygon.
* `Svg.transform?`: a transform list (`matrix translate scale rotate skewX skewY`).
* `Svg.color?`: `none`, `currentColor`, `#rgb`, `#rrggbb`, `rgb(…)` and the basic colour names.
-/

namespace Ink.Svg

/-! ## Numbers -/

/-- A length in user units: a number, optionally with the unit `px`. -/
def length? (s : String) : Option Rat :=
  let s := s.trimAscii.toString
  if s.endsWith "px" then number? (s.dropEnd 2).toString else number? s

/-- Numbers separated by whitespace and commas. -/
partial def numbers? (s : String) : Option (List Rat) :=
  let rec go (c : Cur) (acc : Array Rat) : Option (List Rat) :=
    let c := c.ws
    if c.done then some acc.toList
    else match c.number? with
      | some (v, c) => go c.sep (acc.push v)
      | none => none
  go ⟨s.toList.toArray, 0⟩ #[]

/-- The `points` of a polyline or polygon. An odd trailing number is dropped (SVG draws the
points up to the error); the flag says whether that happened. -/
def points? (s : String) : Option (List Pt × Bool) := do
  let ns ← numbers? s
  let rec pairs : List Rat → List Pt
    | x :: y :: rest => (x, y) :: pairs rest
    | _ => []
  return (pairs ns, ns.length % 2 == 1)

/-! ## Path data -/

/-- The state of the path data reader. -/
structure PathState where
  cur : Pt := (0, 0)
  start : Pt := (0, 0)
  /-- The last control point of a cubic (for `S`) or quadratic (for `T`). -/
  lastCubic : Option Pt := none
  lastQuad : Option Pt := none
  /-- The contour being drawn: its start and segments so far. -/
  open_ : Option (Pt × Array Seg) := none
  done : Array Contour := #[]
  /-- Whether a command has been read. -/
  seen : Bool := false

namespace PathState

/-- Finish the open contour, closed or not. -/
def finish (st : PathState) (closed : Bool) : PathState :=
  match st.open_ with
  | some (s, segs) => { st with open_ := none, done := st.done.push ⟨s, segs.toList, closed⟩ }
  | none => st

/-- Draw a segment, opening a contour at the current point if needed. -/
def push (st : PathState) (s : Seg) : PathState :=
  let (p, segs) := st.open_.getD (st.cur, #[])
  { st with open_ := some (p, segs.push s), cur := s.to }

end PathState

/-- A flag of an arc: a single `0` or `1`, which may touch what follows. -/
def flag? (c : Cur) : Option (Bool × Cur) :=
  match c.peek? with
  | some '0' => some (false, c.next.sep)
  | some '1' => some (true, c.next.sep)
  | _ => none

/-- The reflection of `q` through `p`. -/
def reflect (q p : Pt) : Pt := (2 * p.1 - q.1, 2 * p.2 - q.2)

/-- The number of arguments of a command. -/
def arity (cmd : Char) : Nat :=
  match cmd.toUpper with
  | 'M' | 'L' | 'T' => 2 | 'H' | 'V' => 1 | 'C' => 6 | 'S' | 'Q' => 4 | 'A' => 7 | _ => 0

/-- Read the arguments of one command. -/
def args? (cmd : Char) (c : Cur) : Option (Array Rat × Array Bool × Cur) :=
  if cmd.toUpper == 'A' then do
    let (rx, c) ← c.number?; let c := c.sep
    let (ry, c) ← c.number?; let c := c.sep
    let (r, c) ← c.number?; let c := c.sep
    let (fa, c) ← flag? c
    let (fs, c) ← flag? c
    let (x, c) ← c.number?; let c := c.sep
    let (y, c) ← c.number?; let c := c.sep
    return (#[rx, ry, r, x, y], #[fa, fs], c)
  else
    (List.range (arity cmd)).foldlM (fun (acc, fl, c) _ => do
      let (v, c) ← c.number?
      return (acc.push v, fl, c.sep)) (#[], #[], c)

/-- Apply one command with its arguments. -/
def step (st : PathState) (cmd : Char) (a : Array Rat) (f : Array Bool) : PathState :=
  let rel := cmd.isLower
  let (cx, cy) := st.cur
  let pt (x y : Rat) : Pt := if rel then (cx + x, cy + y) else (x, y)
  let st' := match cmd.toUpper with
    | 'M' =>
      let p := pt a[0]! a[1]!
      let st := st.finish false
      { st with cur := p, start := p }
    | 'L' => st.push (.line (pt a[0]! a[1]!))
    | 'H' => st.push (.line (if rel then cx + a[0]! else a[0]!, cy))
    | 'V' => st.push (.line (cx, if rel then cy + a[0]! else a[0]!))
    | 'C' => st.push (.cubic (pt a[0]! a[1]!) (pt a[2]! a[3]!) (pt a[4]! a[5]!))
    | 'S' =>
      let c₁ := (st.lastCubic.map (reflect · st.cur)).getD st.cur
      st.push (.cubic c₁ (pt a[0]! a[1]!) (pt a[2]! a[3]!))
    | 'Q' => st.push (.quad (pt a[0]! a[1]!) (pt a[2]! a[3]!))
    | 'T' =>
      let c := (st.lastQuad.map (reflect · st.cur)).getD st.cur
      st.push (.quad c (pt a[0]! a[1]!))
    | 'A' => st.push (.arc (if a[0]! < 0 then -a[0]! else a[0]!)
        (if a[1]! < 0 then -a[1]! else a[1]!) a[2]! f[0]! f[1]! (pt a[3]! a[4]!))
    | _ => st
  let lastCubic := match cmd.toUpper with
    | 'C' => some (pt a[2]! a[3]!)
    | 'S' => some (pt a[0]! a[1]!)
    | _ => none
  let lastQuad := match cmd.toUpper with
    | 'Q' => some (pt a[0]! a[1]!)
    | 'T' => some ((st.lastQuad.map (reflect · st.cur)).getD st.cur)
    | _ => none
  { st' with lastCubic, lastQuad }

/-- **Path data to contours.** A syntax error keeps the contours read before it (as SVG
renders them) and is returned as the second component. -/
partial def pathData (d : String) : List Contour × Option String :=
  let rec go (c : Cur) (st : PathState) (cmd : Option Char) : PathState × Option String :=
    let c := c.ws
    if c.done then (st, none) else
    let (cmd', c') := match c.peek? with
      | some ch => if ch.isAlpha then (some ch, c.next.ws) else (cmd, c)
      | none => (cmd, c)
    match cmd' with
    | none => (st, some s!"path data must begin with a moveto, at {c.i}")
    | some k =>
      if k == 'Z' || k == 'z' then
        -- A moveto followed directly by closepath has a zero-length stroke.
        let st := if st.open_.isNone && cmd.isSome then st.push (.line st.cur) else st
        let st := st.finish true
        go c'.sep { st with cur := st.start, lastCubic := none, lastQuad := none } none
      else if arity k == 0 then (st, some s!"unknown path command `{k}` at {c.i}")
      else if !st.seen && !(k == 'M' || k == 'm') then
        (st, some "path data must begin with a moveto")
      else match args? k c' with
        | none => (st, some s!"malformed arguments of `{k}` at {c'.i}")
        | some (a, f, c'') =>
          let st := { step st k a f with seen := true }
          -- After a moveto, further coordinate pairs are linetos.
          let next := if k == 'M' then 'L' else if k == 'm' then 'l' else k
          go c'' st (some next)
  let (st, err) := go ⟨d.toList.toArray, 0⟩ {} none
  ((st.finish false).done.toList, err)

/-! ## Transforms -/

/-- Degrees as written, for rotations and skews. -/
def transform? (s : String) : Option (List Xform) :=
  let rec go (c : Cur) (fuel : Nat) (acc : Array Xform) : Option (List Xform) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let c := c.sep
      if c.done then some acc.toList else do
        let nameEnd := (List.range (c.cs.size - c.i)).find? (fun k => !(c.cs[c.i + k]!.isAlpha))
          |>.getD (c.cs.size - c.i)
        let name := String.ofList (c.cs.extract c.i (c.i + nameEnd)).toList
        let c := ({ c with i := c.i + nameEnd } : Cur).ws
        guard (c.peek? == some '(')
        let close ← (List.range (c.cs.size - c.i)).find? (fun k => c.cs[c.i + k]! == ')')
        let inner := String.ofList (c.cs.extract (c.i + 1) (c.i + close)).toList
        let ns ← numbers? inner
        let x ← match name, ns with
          | "matrix", [a, b, c, d, e, f] => some (Xform.matrix a b c d e f)
          | "translate", [tx] => some (.matrix 1 0 0 1 tx 0)
          | "translate", [tx, ty] => some (.matrix 1 0 0 1 tx ty)
          | "scale", [k] => some (.matrix k 0 0 k 0 0)
          | "scale", [sx, sy] => some (.matrix sx 0 0 sy 0 0)
          | "rotate", [a] => some (.rotate a 0 0)
          | "rotate", [a, x, y] => some (.rotate a x y)
          | "skewX", [a] => some (.skewX a)
          | "skewY", [a] => some (.skewY a)
          | _, _ => none
        go { c with i := c.i + close + 1 } fuel (acc.push x)
  go ⟨s.toList.toArray, 0⟩ (s.length + 1) #[]

/-! ## Colours -/

/-- A hexadecimal digit. -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- The basic and common colour names. -/
def namedColors : List (String × Nat × Nat × Nat) :=
  [("black", 0, 0, 0), ("white", 255, 255, 255), ("red", 255, 0, 0), ("lime", 0, 255, 0),
   ("green", 0, 128, 0), ("blue", 0, 0, 255), ("yellow", 255, 255, 0), ("cyan", 0, 255, 255),
   ("aqua", 0, 255, 255), ("magenta", 255, 0, 255), ("fuchsia", 255, 0, 255),
   ("gray", 128, 128, 128), ("grey", 128, 128, 128), ("silver", 192, 192, 192),
   ("maroon", 128, 0, 0), ("olive", 128, 128, 0), ("navy", 0, 0, 128), ("purple", 128, 0, 128),
   ("teal", 0, 128, 128), ("orange", 255, 165, 0)]

/-- A paint colour: `none` is `some none`; an unknown colour is `none`. -/
def color? (s : String) : Option (Option Color) :=
  let s := s.trimAscii.toString
  let l := s.toLower
  if l == "none" || l == "transparent" then some none
  else if l == "currentcolor" then some (some .current)
  else if s.startsWith "#" then
    let ds := (s.drop 1).toString.toList.filterMap hexDigit?
    if ds.length != s.length - 1 then none else
    match ds with
    | [r, g, b] => some (some (.rgb (17 * r) (17 * g) (17 * b)))
    | [r₁, r₂, g₁, g₂, b₁, b₂] => some (some (.rgb (16 * r₁ + r₂) (16 * g₁ + g₂) (16 * b₁ + b₂)))
    | _ => none
  else if l.startsWith "rgb(" && l.endsWith ")" then
    let inner := ((l.drop 4).dropEnd 1).toString
    let parts := (inner.splitOn ",").map (·.trimAscii.toString)
    let chan (p : String) : Option Nat :=
      if p.endsWith "%" then (number? (p.dropEnd 1).toString).map fun v =>
        (max 0 (min 255 (v * 255 / 100).floor)).toNat
      else (number? p).map fun v => (max 0 (min 255 v.floor)).toNat
    match parts.mapM chan with
    | some [r, g, b] => some (some (.rgb r g b))
    | _ => none
  else (namedColors.lookup l).map fun (r, g, b) => some (.rgb r g b)

end Ink.Svg
