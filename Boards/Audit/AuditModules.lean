/-
`#auditModules P₁ P₂ …` prints, for every theorem declared in the modules whose names start with one of the
prefixes given, the axioms it depends on, grouped by axiom set, and names any theorem that rests on an axiom
outside propext, Classical.choice and Quot.sound (sorryAx included).
-/
import Lean
open Lean Elab Command

elab "#auditModules " prefixes:ident* : command => do
  let env ← getEnv
  let pres := prefixes.toList.map (·.getId)
  let mods := env.header.moduleNames.toList.zipIdx.filter fun (m, _) => pres.any (fun p => p.isPrefixOf m)
  let idxSet : List Nat := mods.map (·.2)
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut groups : Std.HashMap String Nat := {}
  let mut bad : Array Name := #[]
  let mut n : Nat := 0
  for (c, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? c then
      if idxSet.contains i.toNat && (info matches .thmInfo _) && !c.isInternal then
        n := n + 1
        let axs ← liftCoreM (Lean.collectAxioms c)
        let key := toString ((axs.toList.map toString).mergeSort (· ≤ ·))
        groups := groups.insert key (groups.getD key 0 + 1)
        if axs.any (fun a => !std.contains a) then bad := bad.push c
  logInfo m!"modules: {mods.length}; theorems audited: {n}"
  for (k, v) in groups.toList do
    logInfo m!"{v} on {k}"
  logInfo m!"outside the standard three: {bad.size} {bad.toList.take 20}"
