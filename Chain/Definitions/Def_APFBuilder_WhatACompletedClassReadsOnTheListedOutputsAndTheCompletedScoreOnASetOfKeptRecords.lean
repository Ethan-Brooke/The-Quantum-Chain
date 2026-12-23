/-
name: APFBuilder_WhatACompletedClassReadsOnTheListedOutputsAndTheCompletedScoreOnASetOfKeptRecords
title: What a completed class reads on the listed outputs, and the completed score on a set of kept records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026 (MSG builder 612), on the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: definitions only.
statement: in words.
 1. readOf: what a class reads on the listed outputs, each by the side it is listed on.
 2. completedScore: K1's table on a set of kept records, each at its cost, of the numbers that a test and a preparation read.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_K1AsPaper5AsksItOfAScoreOnCompletedClassesTheTwoSpacesBuiltFromTheScoreAloneAndTheirClasses
import Theorems.Thm_APFBuilder_a_score_read_by_classes_that_span_through_a_symmetric_faithful_and_nonnegative_pairing_meets_K1_as_Paper_5_asks_it_and_the_full_readings_of_n_rings_span

set_option autoImplicit false

namespace APFBuilder.K1Closed

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFAuditor.Home275

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- What a completed class of the context reads on its listed outputs, each by the side it is listed on. -/
def readOf {Q : Type*} {n : ℕ} {T : Type*} (side : T → Q → Bool) (out : Fin n × Bool → T) (s : Fin n × Bool → Bool)
    (q : Q) : Outs n := fun i => xor (side (out i) q) (s i)

/-- The completed score: K1's table on a set of kept records `K`, each at its cost, of the numbers that a completed
test and a completed preparation read on the listed outputs. -/
noncomputable def completedScore {Q : Type*} {n : ℕ} {T Pr W : Type*} [DecidableEq T] (side : T → Q → Bool)
    (out : Fin n × Bool → T) (s : Fin n × Bool → Bool) (M : Pr → Set W) (A : Pr → Set W → T → Prop)
    (V : Pr → T → Set W → Prop) (K : Finset W) (eps : ℝ) (e p : Q) : ℝ :=
  recordForm (fun _ : ↥K => eps) (partyMark (outKeeps M A V out K)) (phases (readOf side out s e)) (phases (readOf side out s p))

end Form

end APFBuilder.K1Closed
