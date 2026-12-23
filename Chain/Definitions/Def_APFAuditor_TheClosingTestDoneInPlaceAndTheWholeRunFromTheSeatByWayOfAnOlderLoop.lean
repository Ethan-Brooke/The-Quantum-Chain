/-
name: APFAuditor_TheClosingTestDoneInPlaceAndTheWholeRunFromTheSeatByWayOfAnOlderLoop
title: The closing test done in place, and the whole run from the seat by way of an older loop
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 288, Closet 77380bd96, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. ask: the closing test of every member, on its own rings.
 2. route: prepare from the seat, run loop i, take the way from i to j, and test.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatItIsForLoopsTakenOneAfterAnotherToBeOneContextMadeFiner
import Theorems.Thm_APFSib_any_loops_are_one_context_made_finer_and_every_turn_of_a_ring_is_had_by_one_context_made_finer_whose_loops_turn_that_ring_alone

set_option autoImplicit false

namespace APFAuditor.Trial288

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

open APFSib.OneContextMadeFiner

variable {n : ℕ} (S : ℕ → List (List (RMove n))) (T : Outs n → List (Hold n))

noncomputable def ask (o : Outs n) {j k : ℕ} (hj : j ≤ k) : List (Hold (rings n (size S k))) :=
  heldIn (fun _ => T o) (copies (times' S j k) (S j)) (size S k) (fills S hj)

noncomputable def route (o p : Outs n) {i j k : ℕ} (_hi : i ≤ k) (hj : j ≤ k) :
    List (Hold (rings n (size S k))) :=
  [fromSeat (many p (size S k))] ++ holdsOf (stage S i k) ++
    holdsOf (way S i j k) ++ ask S T o hj

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFAuditor.Trial288
