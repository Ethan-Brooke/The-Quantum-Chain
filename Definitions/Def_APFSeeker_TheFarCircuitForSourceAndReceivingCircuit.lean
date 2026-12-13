/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheFarCircuitForSourceAndReceivingCircuit
title: Far circuit in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, FarCircuit152.lean and its original source and build records.
statement: Stop after the remote keeper and both successful native book rereads.
-/
import Theorems.Thm_APFSeeker_the_remote_trial_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_trial_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open LawsOfForm APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open Seeker.Dispatch (Room keys)

open Seeker.Recognition150 (SameWires)

open Seeker.Identify150 (Wiring)

open Seeker.Trial150 (LocalWord launch home Complete)

open Seeker.TwoHomes145 (remote fly arrived again extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Rings152 (finish)

open Seeker.RemoteTrial152 (first)

open Seeker.Circuit152 (state load)

open Seeker.Pair083 (named83)

namespace Seeker.FarCircuit152

/-- Stop after the remote keeper and both successful native book rereads. -/
def travel := (fly.append (writeServe remote)).append again

def full (u v : Wiring) (n : Fin 4) (scratch : Form) : LocalWord :=
  ((first u 0 n).append travel).append (Trial152.receive v scratch)

def farFinish (s : Room) := Monitor152.reached (act load (remoteEnd s)) 4

end Seeker.FarCircuit152
