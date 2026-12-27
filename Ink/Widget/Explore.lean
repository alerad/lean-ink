import Ink.Figure.Render
import Ink.Widget.Draw

namespace Ink
open Lean Server ProofWidgets
variable {K R : Type}

class Explore (α : Type) where
  html : α → MetaM Html

structure ExplorerProps where
  linked : Bool
  timeline : Bool
  captions : Array String
  info : Array (Array String)
  issues : Array String
  durations : Array String := #[]
  once : Bool := false
  deriving RpcEncodable

@[widget_module] def Explorer : Component ExplorerProps where
  javascript := include_str "explore.js"

def Panels.player [BEq R] [Repr R] (p : Panels R) (style : Style)
    (durations : Array String) (once : Bool) : MetaM Html := do
  let types ← (p.items.flatMap (fun (_,s) => s.declarations.map Prod.snd)).eraseDups.mapM fun n => do
    let decl ← getConstInfo n
    let statement ← Meta.ppExpr decl.type
    return (n,statement.pretty)
  let ids := (p.items.flatMap fun (_,s) => s.drawing.references).eraseDups
  let info := p.items.map fun (_,s) => (ids.map fun r =>
    let props := s.properties.filterMap fun (x,k,v) =>
      if x == r then some (k ++ ": " ++ v) else none
    let links := s.declarations.filterMap fun (x,n) =>
      if x == r then some ("Declaration: " ++ n.toString ++ " : " ++ (types.lookup n).getD "") else none
    let deps := (s.related r).map fun x => "Depends on: " ++ reprStr x
    String.intercalate "\n" ([reprStr r] ++ props ++ links ++ deps)).toArray
  let frames := p.items.map fun (_,s) => Camera.compileProjected s style.size
  let children := frames.map fun c =>
    (c.svg style fun x => toString (ids.idxOf x)).toHtml
  return Html.ofComponent Explorer ⟨p.link,p.timeline,(p.items.map Prod.fst).toArray,info.toArray,
    (frames.flatMap fun c => c.diagnostics).eraseDups.toArray,durations,once⟩ children.toArray

def Panels.html [BEq R] [Repr R] (p : Panels R) : MetaM Html :=
  p.player {size := 360} #[] false

instance [BEq R] [Repr R] : Explore (Panels R) := ⟨Panels.html⟩
instance [BEq R] [Repr R] : Explore (Scene K R) :=
  ⟨fun s => Panels.html ⟨[("",s.projected)],false,false⟩⟩
instance [BEq R] [Repr R] [Projection K] : Explore (Figure K R) :=
  ⟨fun d => Explore.html d.scene⟩

syntax "#explore " term : command
-- Panel lookup needs canonical positions at both ends of the expanded #html command.
macro_rules
  | `(#explore $t:term) => do
    return (← `(#html Ink.Explore.html $t)).raw.setInfo (Lean.SourceInfo.fromRef (← Lean.getRef) (canonical := true))
end Ink
