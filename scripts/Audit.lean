import Ink
open Lean Elab Command

-- Select by defining module, not namespace: include private and generated declarations.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Ink).isPrefixOf mod do continue
    for name in data.constNames do
      count := count + 1
      let axioms ← liftCoreM (collectAxioms name)
      let extra := axioms.filter fun a => !allowed.contains a
      -- Lean generates an unsafe runtime tag for WithRpcRef. Check the
      -- entire generated body, not just its name. No safe declaration,
      -- including the public instance, gets an additional dependency.
      if mod == `Ink.Widget.Drag && name.eraseMacroScopes == `Ink.instImpl then
        let ci ← getConstInfo name
        let tag := mkApp2 (mkConst ``TypeName.mk [Level.zero])
          (mkConst ``Ink.Draggable) (toExpr ``Ink.Draggable)
        if ci.isUnsafe && ci.value? (allowOpaque := true) == some tag &&
            extra == #[`lcProof] then continue
      unless extra.isEmpty do
        logError m!"{mod}: {name} depends on {extra}"
  if count == 0 then throwError "No Ink declarations found"
  logInfo m!"Checked {count} Ink declarations"
