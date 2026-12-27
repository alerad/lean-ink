import Ink.Construction.Compose
open Ink

def whole : Ink.Term := .seg (0, 0) (1, 0)
def parts : Ink.Term :=
  .overlay (.seg (0, 0) (1/2, 0)) (.seg (1/2, 0) (1, 0))

example : whole.support = parts.support := by
  apply Term.support_eq_of_drawsSame
  decide +kernel
