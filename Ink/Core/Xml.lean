/-!
# A small XML reader

Story: `Ink.Graphics`.

Enough XML for SVG files: the declaration and processing instructions, comments, a `DOCTYPE`
(with an internal subset), `CDATA`, elements with single- or double-quoted attributes, character
references and the five predefined entities. Namespace prefixes are kept in names (`xlink:href`);
`Xml.localName` drops them.

* `Xml`, `Xml.name`, `Xml.attr?`, `Xml.elems`, `Xml.localName`: a parsed document tree.
* `Xml.parse`: text to the root element, or an error with its offset.
-/

namespace Ink

/-- An XML element or a run of text. -/
inductive Xml where
  | elem (name : String) (attrs : List (String × String)) (children : List Xml)
  | text (s : String)
  deriving Inhabited, Repr

namespace Xml
/-- Escape the characters XML reserves. -/
def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '<' => "&lt;" | '>' => "&gt;" | '&' => "&amp;" | '"' => "&quot;" | c => c.toString) ""

/-- The node as SVG text. -/
partial def render : Xml → String
  | .text s => escape s
  | .elem tag attrs children =>
    let a := String.join (attrs.map fun (k, v) => s!" {k}=\"{escape v}\"")
    if children.isEmpty then s!"<{tag}{a}/>"
    else s!"<{tag}{a}>" ++ String.join (children.map render) ++ s!"</{tag}>"

/-- Set an attribute of an element, replacing an earlier value. -/
def attr (k v : String) : Xml → Xml
  | .elem tag attrs children => .elem tag ((attrs.filter (·.1 != k)) ++ [(k, v)]) children
  | n => n



/-- A name without its namespace prefix: `svg:path ↦ path`. -/
def localName (n : String) : String :=
  match n.splitOn ":" with
  | [_, l] => l
  | _ => n

/-- The element's name (empty for text). -/
def name : Xml → String
  | .elem n _ _ => n
  | .text _ => ""

/-- An attribute, by its name. -/
def attr? (x : Xml) (k : String) : Option String :=
  match x with
  | .elem _ attrs _ => attrs.lookup k
  | .text _ => none

/-- The element children. -/
def elems : Xml → List Xml
  | .elem _ _ cs => cs.filter fun | .elem .. => true | .text _ => false
  | .text _ => []

/-- The concatenated text inside an element. -/
partial def textContent : Xml → String
  | .elem _ _ cs => String.join (cs.map textContent)
  | .text s => s

/-! ## Parsing -/

/-- The parser: a position in the text, failing with a message. -/
abbrev Parser := ReaderT (Array Char) (StateT Nat (Except String))

/-- Fail, naming the offset. -/
def fail {α : Type} (msg : String) : Parser α := do
  throw s!"XML, at character {← get}: {msg}"

/-- The next character, if any. -/
def peek? : Parser (Option Char) := do return (← read)[← get]?

/-- Whether the text continues with `s`. -/
def startsWith (s : String) : Parser Bool := do
  let a ← read
  let i ← get
  return s.toList.zipIdx.all fun (c, k) => a[i + k]? == some c

/-- Skip `n` characters. -/
def skip (n : Nat := 1) : Parser Unit := modify (· + n)

/-- Skip `s`, which must come next. -/
def expect (s : String) : Parser Unit := do
  if ← startsWith s then skip s.length else fail s!"expected `{s}`"

/-- Skip whitespace. -/
partial def ws : Parser Unit := do
  if let some c ← peek? then
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then skip; ws

/-- Characters up to, not including, `stop`, which is then skipped. -/
partial def upTo (stop : String) : Parser String := do
  let rec go (acc : Array Char) : Parser String := do
    if ← startsWith stop then skip stop.length; return String.ofList acc.toList
    match ← peek? with
    | some c => skip; go (acc.push c)
    | none => fail s!"unterminated, expected `{stop}`"
  go #[]

/-- Whether a character may be part of a name. -/
def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':' || c.val ≥ 128

/-- A name. -/
partial def name' : Parser String := do
  let rec go (acc : Array Char) : Parser String := do
    match ← peek? with
    | some c => if isNameChar c then skip; go (acc.push c) else return String.ofList acc.toList
    | none => return String.ofList acc.toList
  let n ← go #[]
  if n.isEmpty then fail "expected a name" else return n

/-- Decode character references and the predefined entities; unknown entities stay as written. -/
partial def decode (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '&' then
      let mut j := i + 1
      while j < cs.size && cs[j]! != ';' && j < i + 12 do j := j + 1
      if j < cs.size && cs[j]! == ';' then
        let ent := String.ofList (cs.extract (i + 1) j).toList
        let rep : Option Char :=
          match ent with
          | "amp" => some '&' | "lt" => some '<' | "gt" => some '>' | "quot" => some '"'
          | "apos" => some '\''
          | _ =>
            if ent.startsWith "#x" || ent.startsWith "#X" then
              ((ent.drop 2).toString.toList.foldlM (fun (n : Nat) (d : Char) =>
                if d.isDigit then some (16 * n + (d.toNat - '0'.toNat))
                else if 'a' ≤ d.toLower && d.toLower ≤ 'f' then
                  some (16 * n + (d.toLower.toNat - 'a'.toNat + 10))
                else none) 0).map Char.ofNat
            else if ent.startsWith "#" then
              (ent.drop 1).toString.toNat?.map Char.ofNat
            else none
        match rep with
        | some r => out := out.push r; i := j + 1
        | none => out := out.push c; i := i + 1
      else
        out := out.push c; i := i + 1
    else
      out := out.push c; i := i + 1
  return String.ofList out.toList

/-- An attribute value in single or double quotes. -/
def quoted : Parser String := do
  match ← peek? with
  | some '"' => skip; return decode (← upTo "\"")
  | some '\'' => skip; return decode (← upTo "'")
  | _ => fail "expected a quoted attribute value"

/-- Skip a `DOCTYPE`, including a bracketed internal subset. -/
partial def doctype : Parser Unit := do
  let rec go (depth : Nat) : Parser Unit := do
    if ← startsWith "<!--" then skip 4; let _ ← upTo "-->"; go depth
    else match ← peek? with
    | some '[' => skip; go (depth + 1)
    | some ']' => skip; go (depth - 1)
    | some '>' => skip; if depth > 0 then go depth
    | some '"' => skip; let _ ← upTo "\""; go depth
    | some '\'' => skip; let _ ← upTo "'"; go depth
    | some _ => skip; go depth
    | none => fail "unterminated DOCTYPE"
  go 0

/-- Skip comments, processing instructions, `DOCTYPE`s and whitespace. -/
partial def misc : Parser Unit := do
  ws
  if ← startsWith "<!--" then skip 4; let _ ← upTo "-->"; misc
  else if ← startsWith "<?" then skip 2; let _ ← upTo "?>"; misc
  else if ← startsWith "<!DOCTYPE" then skip 9; doctype; misc

mutual

/-- An element, starting at `<`. -/
partial def element : Parser Xml := do
  expect "<"
  let n ← name'
  let rec attrs (acc : Array (String × String)) : Parser (Array (String × String)) := do
    ws
    match ← peek? with
    | some '/' | some '>' => return acc
    | some _ =>
      let k ← name'
      ws; expect "="; ws
      let v ← quoted
      attrs (acc.push (k, v))
    | none => fail "unterminated start tag"
  let as ← attrs #[]
  if ← startsWith "/>" then skip 2; return .elem n as.toList []
  expect ">"
  let cs ← content #[]
  expect "</"
  let n' ← name'
  if n' != n then fail s!"`</{n'}>` closes `<{n}>`"
  ws; expect ">"
  return .elem n as.toList cs.toList

/-- Children up to the closing tag. -/
partial def content (acc : Array Xml) : Parser (Array Xml) := do
  if ← startsWith "</" then return acc
  if ← startsWith "<!--" then skip 4; let _ ← upTo "-->"; content acc
  else if ← startsWith "<![CDATA[" then skip 9; content (acc.push (.text (← upTo "]]>")))
  else if ← startsWith "<?" then skip 2; let _ ← upTo "?>"; content acc
  else if ← startsWith "<" then content (acc.push (← element))
  else
    match ← peek? with
    | none => fail "unterminated element"
    | some _ =>
      let rec go (t : Array Char) : Parser String := do
        match ← peek? with
        | some '<' | none => return String.ofList t.toList
        | some c => skip; go (t.push c)
      content (acc.push (.text (decode (← go #[]))))

end

/-- **Parse an XML document** to its root element. -/
def parse (s : String) : Except String Xml := do
  let s := if s.startsWith "\uFEFF" then (s.drop 1).toString else s
  let p : Parser Xml := do
    misc
    let e ← element
    misc
    if (← peek?).isSome then fail "text after the root element"
    return e
  let (e, _) ← (p.run s.toList.toArray).run 0
  return e

end Xml

end Ink
