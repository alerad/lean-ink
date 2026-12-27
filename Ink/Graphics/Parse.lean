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

/-- Standard SVG 1.1 / CSS named colours. -/
def namedColors : List (String × Nat × Nat × Nat) :=
  [("aliceblue", 240, 248, 255), ("antiquewhite", 250, 235, 215), ("aqua", 0, 255, 255),
   ("aquamarine", 127, 255, 212), ("azure", 240, 255, 255), ("beige", 245, 245, 220),
   ("bisque", 255, 228, 196), ("black", 0, 0, 0), ("blanchedalmond", 255, 235, 205),
   ("blue", 0, 0, 255), ("blueviolet", 138, 43, 226), ("brown", 165, 42, 42),
   ("burlywood", 222, 184, 135), ("cadetblue", 95, 158, 160), ("chartreuse", 127, 255, 0),
   ("chocolate", 210, 105, 30), ("coral", 255, 127, 80), ("cornflowerblue", 100, 149, 237),
   ("cornsilk", 255, 248, 220), ("crimson", 220, 20, 60), ("cyan", 0, 255, 255),
   ("darkblue", 0, 0, 139), ("darkcyan", 0, 139, 139), ("darkgoldenrod", 184, 134, 11),
   ("darkgray", 169, 169, 169), ("darkgreen", 0, 100, 0), ("darkgrey", 169, 169, 169),
   ("darkkhaki", 189, 183, 107), ("darkmagenta", 139, 0, 139), ("darkolivegreen", 85, 107, 47),
   ("darkorange", 255, 140, 0), ("darkorchid", 153, 50, 204), ("darkred", 139, 0, 0),
   ("darksalmon", 233, 150, 122), ("darkseagreen", 143, 188, 143), ("darkslateblue", 72, 61, 139),
   ("darkslategray", 47, 79, 79), ("darkslategrey", 47, 79, 79), ("darkturquoise", 0, 206, 209),
   ("darkviolet", 148, 0, 211), ("deeppink", 255, 20, 147), ("deepskyblue", 0, 191, 255),
   ("dimgray", 105, 105, 105), ("dimgrey", 105, 105, 105), ("dodgerblue", 30, 144, 255),
   ("firebrick", 178, 34, 34), ("floralwhite", 255, 250, 240), ("forestgreen", 34, 139, 34),
   ("fuchsia", 255, 0, 255), ("gainsboro", 220, 220, 220), ("ghostwhite", 248, 248, 255),
   ("gold", 255, 215, 0), ("goldenrod", 218, 165, 32), ("gray", 128, 128, 128),
   ("green", 0, 128, 0), ("greenyellow", 173, 255, 47), ("grey", 128, 128, 128),
   ("honeydew", 240, 255, 240), ("hotpink", 255, 105, 180), ("indianred", 205, 92, 92),
   ("indigo", 75, 0, 130), ("ivory", 255, 255, 240), ("khaki", 240, 230, 140),
   ("lavender", 230, 230, 250), ("lavenderblush", 255, 240, 245), ("lawngreen", 124, 252, 0),
   ("lemonchiffon", 255, 250, 205), ("lightblue", 173, 216, 230), ("lightcoral", 240, 128, 128),
   ("lightcyan", 224, 255, 255), ("lightgoldenrodyellow", 250, 250, 210), ("lightgray", 211, 211, 211),
   ("lightgreen", 144, 238, 144), ("lightgrey", 211, 211, 211), ("lightpink", 255, 182, 193),
   ("lightsalmon", 255, 160, 122), ("lightseagreen", 32, 178, 170), ("lightskyblue", 135, 206, 250),
   ("lightslategray", 119, 136, 153), ("lightslategrey", 119, 136, 153), ("lightsteelblue", 176, 196, 222),
   ("lightyellow", 255, 255, 224), ("lime", 0, 255, 0), ("limegreen", 50, 205, 50),
   ("linen", 250, 240, 230), ("magenta", 255, 0, 255), ("maroon", 128, 0, 0),
   ("mediumaquamarine", 102, 205, 170), ("mediumblue", 0, 0, 205), ("mediumorchid", 186, 85, 211),
   ("mediumpurple", 147, 112, 219), ("mediumseagreen", 60, 179, 113), ("mediumslateblue", 123, 104, 238),
   ("mediumspringgreen", 0, 250, 154), ("mediumturquoise", 72, 209, 204), ("mediumvioletred", 199, 21, 133),
   ("midnightblue", 25, 25, 112), ("mintcream", 245, 255, 250), ("mistyrose", 255, 228, 225),
   ("moccasin", 255, 228, 181), ("navajowhite", 255, 222, 173), ("navy", 0, 0, 128),
   ("oldlace", 253, 245, 230), ("olive", 128, 128, 0), ("olivedrab", 107, 142, 35),
   ("orange", 255, 165, 0), ("orangered", 255, 69, 0), ("orchid", 218, 112, 214),
   ("palegoldenrod", 238, 232, 170), ("palegreen", 152, 251, 152), ("paleturquoise", 175, 238, 238),
   ("palevioletred", 219, 112, 147), ("papayawhip", 255, 239, 213), ("peachpuff", 255, 218, 185),
   ("peru", 205, 133, 63), ("pink", 255, 192, 203), ("plum", 221, 160, 221),
   ("powderblue", 176, 224, 230), ("purple", 128, 0, 128), ("rebeccapurple", 102, 51, 153),
   ("red", 255, 0, 0), ("rosybrown", 188, 143, 143), ("royalblue", 65, 105, 225),
   ("saddlebrown", 139, 69, 19), ("salmon", 250, 128, 114), ("sandybrown", 244, 164, 96),
   ("seagreen", 46, 139, 87), ("seashell", 255, 245, 238), ("sienna", 160, 82, 45),
   ("silver", 192, 192, 192), ("skyblue", 135, 206, 235), ("slateblue", 106, 90, 205),
   ("slategray", 112, 128, 144), ("slategrey", 112, 128, 144), ("snow", 255, 250, 250),
   ("springgreen", 0, 255, 127), ("steelblue", 70, 130, 180), ("tan", 210, 180, 140),
   ("teal", 0, 128, 128), ("thistle", 216, 191, 216), ("tomato", 255, 99, 71),
   ("turquoise", 64, 224, 208), ("violet", 238, 130, 238), ("wheat", 245, 222, 179),
   ("white", 255, 255, 255), ("whitesmoke", 245, 245, 245), ("yellow", 255, 255, 0),
   ("yellowgreen", 154, 205, 50)]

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
