import Ink.Interaction.Basic
namespace Ink
def Interaction.protocolVersion : Nat := 1

structure ExplorerProtocol where
  version : Nat := Interaction.protocolVersion
  refsAttr : String := "data-refs"
  layerAttr : String := "data-layer"
  occurrenceAttr : String := "data-occ"
  deriving Lean.ToJson, Lean.FromJson

def Interaction.decorate {R : Type} (encode : R → String) (m : Interaction R)
    (node : Xml) (p : ExplorerProtocol := {}) : Xml :=
  .elem "g" [(p.refsAttr,String.intercalate " " (m.refs.map encode)),
    (p.layerAttr,m.layer),(p.occurrenceAttr,toString m.occurrence)] [node]
end Ink
