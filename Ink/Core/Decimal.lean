namespace Ink.Svg
/-- A cursor over characters. -/
structure Cur where
  cs : Array Char
  i : Nat := 0

namespace Cur

/-- The next character, if any. -/
def peek? (c : Cur) : Option Char := c.cs[c.i]?

/-- Whether the cursor is at the end. -/
def done (c : Cur) : Bool := c.i ≥ c.cs.size

/-- Skip one character. -/
def next (c : Cur) : Cur := { c with i := c.i + 1 }

/-- Whether a character separates numbers. -/
def isWs (ch : Char) : Bool := ch == ' ' || ch == '\n' || ch == '\t' || ch == '\r' || ch == '\x0c'

/-- Skip whitespace. -/
partial def ws (c : Cur) : Cur := match c.peek? with
  | some ch => if isWs ch then ws c.next else c
  | none => c

/-- Skip whitespace, at most one comma, and whitespace. -/
def sep (c : Cur) : Cur :=
  let c := c.ws
  if c.peek? == some ',' then c.next.ws else c

/-- Digits, as their value and count. -/
partial def digits (c : Cur) (n : Nat := 0) (k : Nat := 0) : Cur × Nat × Nat :=
  match c.peek? with
  | some ch => if ch.isDigit then digits c.next (10 * n + (ch.toNat - '0'.toNat)) (k + 1)
    else (c, n, k)
  | none => (c, n, k)

/-- An exact number: optional sign, digits with an optional fraction, optional exponent. -/
def number? (c : Cur) : Option (Rat × Cur) := do
  let (neg, c) := match c.peek? with
    | some '-' => (true, c.next)
    | some '+' => (false, c.next)
    | _ => (false, c)
  let (c, ip, ik) := digits c
  let (c, fp, fk) := if c.peek? == some '.' then digits c.next else (c, 0, 0)
  if ik + fk = 0 then none
  let m : Rat := ip + (fp : Rat) / (10 ^ fk : Nat)
  -- An exponent only when `e` is followed by digits (`1em` is a number and a unit).
  let (c, e) : Cur × Int :=
    if c.peek? == some 'e' || c.peek? == some 'E' then
      let c' := c.next
      let (eneg, c'') := match c'.peek? with
        | some '-' => (true, c'.next)
        | some '+' => (false, c'.next)
        | _ => (false, c')
      let (c''', ev, ek) := digits c''
      if ek = 0 then (c, 0) else (c''', if eneg then -(ev : Int) else ev)
    else (c, 0)
  if e.natAbs > 10000 then none
  let v : Rat := if e ≥ 0 then m * ((10 ^ e.toNat : Nat) : Rat) else m / ((10 ^ e.natAbs : Nat) : Rat)
  return (if neg then -v else v, c)

end Cur

/-- A string that is exactly one number (surrounding whitespace allowed). -/
def number? (s : String) : Option Rat := do
  let (v, c) ← (Cur.ws ⟨s.toList.toArray, 0⟩).number?
  if c.ws.done then some v else none

end Ink.Svg

namespace Ink.Decimal
def parse? := Svg.number?

/-- Remove powers of 2 and 5, counting the decimal places needed. -/
private partial def factors (n k : Nat) : Nat × Nat :=
  if n == 0 then (1,k)
  else if n % 10 == 0 then factors (n/10) (k+1)
  else if n % 2 == 0 then factors (n/2) (k+1)
  else if n % 5 == 0 then factors (n/5) (k+1)
  else (n,k)

def scale (q : Rat) := (factors q.den 0).1
def terminates (q : Rat) := scale q == 1

def rounded (digits : Nat) (q : Rat) : String :=
  let n := (q.num.natAbs * 10^digits + q.den/2) / q.den
  let s := toString n
  let s := String.ofList (List.replicate (digits+1-s.length) '0') ++ s
  let fp := ((s.drop (s.length-digits)).toString.toList.reverse.dropWhile (· == '0')).reverse
  (if q.num < 0 && n != 0 then "-" else "") ++ (s.take (s.length-digits)).toString ++
    (if fp.isEmpty then "" else "." ++ String.ofList fp)

def exact? (q : Rat) : Option String :=
  let (rest,k) := factors q.den 0
  if rest == 1 then some (rounded k q) else none
end Ink.Decimal
