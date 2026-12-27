import Ink.Widget

open Lean Elab Command

-- ProofWidgets records the expanded command. Lean.Widget.getWidgets needs
-- canonical positions at BOTH ends, including generated default arguments.
elab "#check_widget_range " cmd:command : command => do
  let some expanded ← withRef cmd <| liftMacroM <| Macro.expandMacro? cmd
    | throwError "expected a widget macro"
  let some r := expanded.getRange? (canonicalOnly := true)
    | throwError "widget is invisible to the language server"
  unless some r == cmd.raw.getRange? do
    throwError "widget range changed"

#check_widget_range #draw p
#check_widget_range #draw (s := {size := 128}) p
#check_widget_range #animate story
#check_widget_range #animate story with { playback := .once }
#check_widget_range #explore
  panels
#check_widget_range #drag demo
