/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheRingTestForSourceAndReceivingCircuit
title: Ring test in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RingTest152.lean and its original source and build records.
statement: The physical part of the selected ring test after the original serving prefix.
-/
import Theorems.Thm_APFSeeker_the_erase_statements_for_matched_circuit_tests

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires checks)

open Seeker.Trial150 (LocalWord)

open Seeker.Prepare150 (atPhase reached)

namespace Seeker.Rings152

/-- The physical part of the selected ring test after the original serving prefix. -/
def offer (w : Wiring) (k : Fin 2) (n : Fin 4) : LocalWord :=
  (Prepare150.knocks k n.val).append (checks w k 4)

def finish (k : Fin 2) (n : Fin 4) (s : Room) : Room :=
  Series150.stage k (reached k n.val s) 4

end Seeker.Rings152
