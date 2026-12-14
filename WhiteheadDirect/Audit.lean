module

public import WhiteheadDirect
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Audit each of the four libraries through the public entry point.
The default build runs this module separately from the library import. -/

@[expose] public section

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[`WhiteheadDirect, `CyclicTowers, `IdentitySystem, `OAI] do
    let mut modules : Nat := 0
    let mut declarations : Nat := 0
    for name in env.header.moduleNames, data in env.header.moduleData do
      if root.isPrefixOf name then
        modules := modules + 1
        for decl in data.constNames do
          for dep in (← collectAxioms decl) do
            unless permitted.contains dep do
              throwError "{decl} in {name} depends on the unexpected axiom {dep}"
          declarations := declarations + 1
    if declarations == 0 then
      throwError "No declarations found under {root}"
    logInfo m!"{root}: checked {declarations} declarations in {modules} modules."
