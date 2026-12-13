/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheTrialForSourceAndReceivingCircuit
title: Trial in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Trial152.lean and its original source and build records.
statement: Defines trial data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_monitor_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Identify150 (Wiring eightWiring)

open Seeker.Recognition150 (test SameWires)

open Seeker.Circuit152 (load state)

open Seeker.Monitor152 (schedule)

namespace Seeker.Trial152

noncomputable abbrev sourceEnd (n : Fin 4) :=
  Series150.stage 0 (Prepare150.reached 0 n.val home) 4

noncomputable abbrev loadedEnd (n : Fin 4) := act load (sourceEnd n)

noncomputable abbrev scratch : Form := home.2.1 0

def receive (w : Wiring) (memory : Form) : LocalWord := .cons load (schedule w memory 4)

noncomputable def history (n : Fin 4) (w : Wiring) : LocalWord :=
  (Series150.serial 0 n).append (receive w scratch)

end Seeker.Trial152
