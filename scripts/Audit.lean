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
      unless extra.isEmpty do
        logError m!"{mod}: {name} depends on {extra}"
  if count == 0 then throwError "No Ink declarations found"
  logInfo m!"Checked {count} Ink declarations"
