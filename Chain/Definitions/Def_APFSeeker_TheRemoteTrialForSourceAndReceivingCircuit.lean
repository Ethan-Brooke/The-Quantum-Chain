/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheRemoteTrialForSourceAndReceivingCircuit
title: Remote trial in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RemoteTrial152.lean and its original source and build records.
statement: Defines remote trial data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_remote_cut_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_ring_test_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Wiring)

open Seeker.Recognition150 (SameWires)

open Seeker.Domain089 (serveThenSettle89)

open Seeker.Trial150 (LocalWord home launch Complete)

open Seeker.TwoHomes145 (remote extra)

open Seeker.Pair083 (named83)

open Seeker.Rings152 (offer finish)

open Seeker.RemoteCut152 (remoteWord stable)

namespace Seeker.RemoteTrial152

def first (u : Wiring) (i : Fin 2) (n : Fin 4) := serveThenSettle89.append (offer u i n)

def word (u v : Wiring) (i j : Fin 2) (n q : Fin 4) :=
  ((first u i n).append remoteWord).append (offer v j q)

end Seeker.RemoteTrial152
