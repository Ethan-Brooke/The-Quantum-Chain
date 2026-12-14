/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheSignalForSourceAndReceivingCircuit
title: Signal in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Signal152.lean and its original source and build records.
statement: Defines signal data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Trial152 (sourceEnd)

open Seeker.Circuit152 (load)

open Seeker.Interface149 (Phase eight)

open Seeker.Domain089 (context89)

namespace Seeker.Signal152

def preword (n : Fin 4) : Bool → LocalWord
  | false => Series150.serial 0 n
  | true => (Series150.serial 0 n).append (Knock132.nativeWord 0)

noncomputable def before (n : Fin 4) : Bool → Room
  | false => sourceEnd n
  | true => Knock132.after 0 (sourceEnd n)

def loaded (n : Fin 4) (turn : Bool) : LocalWord := (preword n turn).append (.single load)

noncomputable def delivered (n : Fin 4) (turn : Bool) : Room := act load (before n turn)

def phase : Bool → Phase
  | false => 0
  | true => 1

def target (i : Fin 8) : LocalWord := Tap150.test (Timed150.j 1 i)

end Seeker.Signal152
