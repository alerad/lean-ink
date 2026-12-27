import Ink.Interaction.Protocol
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
  protocol : ExplorerProtocol := {}
  deriving RpcEncodable

@[widget_module] def Explorer : Component ExplorerProps where
  javascript := include_str "explore.js"

def ExploreDocument.html [BEq R] [Repr R] (p : ExploreDocument R)
    (durations : Array String := #[]) (once : Bool := false)
    (describe : Name → MetaM String := fun n => do
      let decl ← getConstInfo n
      return "Declaration: " ++ n.toString ++ " : " ++ (← Meta.ppExpr decl.type).pretty) :
    MetaM Html := do
  let names := (p.panels.flatMap fun panel => panel.annotations.flatMap (·.declarations)).eraseDups
  let types ← names.mapM fun n => do return (n, ← describe n)
  let ids := (p.panels.flatMap fun panel => panel.refs ++
    panel.annotations.flatMap fun a => a.ref :: a.dependencies).eraseDups
  let info := p.panels.map fun panel => (ids.map fun r =>
    let notes := panel.annotations.flatMap fun a =>
      if a.ref != r then [] else
      (a.properties.map fun (k,v) => k ++ ": " ++ v) ++
      (a.declarations.map fun n => (types.lookup n).getD "") ++
      (a.dependencies.map fun x => "Depends on: " ++ reprStr x)
    String.intercalate "\n" (reprStr r :: notes)).toArray
  let children := p.panels.map fun panel => (panel.render fun x => toString (ids.idxOf x)).toHtml
  return Html.ofComponent Explorer {
    linked := p.linked, timeline := p.timeline, captions := (p.panels.map (·.title)).toArray
    info := info.toArray, issues := (p.panels.flatMap (·.issues)).eraseDups.toArray
    durations, once } children.toArray

instance (priority := low) {α : Type} [Explorable α R] [BEq R] [Repr R] : Explore α :=
  ⟨fun a => (Explorable.document a).html⟩

def Panels.document [BEq R] (p : Panels R) (style : Style) : ExploreDocument R :=
  let panels := p.items.map fun (name,s) =>
    let c := Camera.projectPage s style
    let refs := s.drawing.references
    let notes := refs.eraseDups.map fun r => Annotation.mk r
      (s.properties.filterMap fun (x,k,v) => if x == r then some (k,v) else none)
      (s.related r) (s.declarations.filterMap fun (x,n) => if x == r then some n else none)
    ExplorePanel.mk name (fun ids => c.svg style ids) refs notes s.diagnostics
  ⟨panels,p.link,p.timeline⟩

def Panels.player [BEq R] [Repr R] (p : Panels R) (style : Style)
    (durations : Array String) (once : Bool) : MetaM Html :=
  (p.document style).html durations once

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
