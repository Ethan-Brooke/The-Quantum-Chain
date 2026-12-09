import Boards.Calls.Board
import Boards.K1K2.Board
import Boards.K3Chain.Board
import Boards.K4.Board
import Boards.Map.Board
open Lean Elab Command
elab "#indexTheorems" : command => do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut lines : Array String := #[]
  for (c, info) in env.constants.toList do
    if c.isInternal then continue
    if let some i := env.getModuleIdxFor? c then
      let m := names[i.toNat]!
      if (`Theorems).isPrefixOf m || (`Definitions).isPrefixOf m then
        match info with
        | .thmInfo _ =>
          let axs ← liftCoreM (Lean.collectAxioms c)
          let ax := ((axs.toList.map toString).mergeSort (· ≤ ·))
          lines := lines.push s!"T\t{m}\t{c}\t{String.intercalate "," ax}"
        | .defnInfo _ => lines := lines.push s!"D\t{m}\t{c}\t"
        | .inductInfo _ => lines := lines.push s!"D\t{m}\t{c}\t"
        | _ => pure ()
  IO.FS.writeFile "index.tsv" (String.intercalate "\n" lines.toList)
  logInfo m!"{lines.size}"
#indexTheorems
