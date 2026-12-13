/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheTimedForModulatorIdentification
title: Timed in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Timed150.lean and its original source and build records.
statement: Ring gates occupy off-list cells 1 through 8, or 10 through 17.
-/
import Theorems.Thm_APFSeeker_the_split_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_history_statements_for_held_modulator_states

set_option autoImplicit false

open LawsOfForm APFOne

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (eight input)

open Seeker.Split150 (mid)

namespace Seeker.Timed150

/-- Ring gates occupy off-list cells 1 through 8, or 10 through 17. -/
def j (k : Fin 2) (gate : Fin 8) : Fin 18 :=
  if k = 0 then ⟨gate.val + 1, by omega⟩ else ⟨gate.val + 1 + 9, by omega⟩

end Seeker.Timed150
