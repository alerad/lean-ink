import Ink.Core.Xml
import Lean.Data.Json

namespace Ink
structure Interaction (R : Type) where
  refs : List R := []
  layer : String := ""
  occurrence : Nat
  deriving Repr, DecidableEq

structure Annotation (R : Type) where
  ref : R
  properties : List (String × String) := []
  dependencies : List R := []
  declarations : List Lean.Name := []

structure Interactive (R α : Type) where
  value : α
  interaction : Interaction R

structure ExplorePanel (R : Type) where
  title : String := ""
  render : (R → String) → Xml
  refs : List R := []
  annotations : List (Annotation R) := []
  issues : List String := []

structure ExploreDocument (R : Type) where
  panels : List (ExplorePanel R)
  linked : Bool := true
  timeline : Bool := false

class Explorable (α : Type) (R : outParam Type) where
  document : α → ExploreDocument R
end Ink
