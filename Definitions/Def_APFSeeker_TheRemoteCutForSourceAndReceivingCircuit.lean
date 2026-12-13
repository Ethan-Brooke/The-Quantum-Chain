/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_TheRemoteCutForSourceAndReceivingCircuit
title: Remote cut in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, RemoteCut152.lean and its original source and build records.
statement: Defines remote cut data for source and receiving circuit, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_identity_statements_for_service_at_two_homes
import Theorems.Thm_APFSeeker_the_erase_statements_for_matched_circuit_tests

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFMark.Inside (twoModulators sideAt drawCell marksAt)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Derivation (flatFinish)

open Seeker.TwoHomes145 (remote fly arrived extra readHome again)

open LawsOfForm

namespace Seeker.RemoteCut152

def remoteEnd (s : Room) : Room := ServingMotion.finish (act (writer remote) (arrived s))

def remoteWord := ((fly.append (writeServe remote)).append again).append Load084.sweep84

def stable (s : Room) := Return.settled (remoteEnd s)

end Seeker.RemoteCut152
