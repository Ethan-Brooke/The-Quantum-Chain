/-
name: APFAuditor_TheCommonKnockAsAHoldDoneTwiceAndTheWordThatDrawsEverythingAndThenTurnsTwice
title: The common knock as a hold, done twice, and the word that draws everything and then turns twice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (274), Closet branch auditor/274-9194a116, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. knock, twice: the common knock as a hold, and the word of two of them. after: the state two common knocks on. paid: every
    reading drawn, and then the two knocks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatATaskReadsOnStatesAndTheHalfTurnOfOneRingAgainstRingNought
import Theorems.Thm_APFSib_with_none_left_out_no_member_of_a_joint_group_is_on_the_occupants_own_list_nothing_is_held_on_a_recorded_distinction_and_each_ring_stays_held_on_its_own_outputs

set_option autoImplicit false

namespace APFAuditor.Reentry274

open APFPaper1.Continuation APFB06 APFB06.SentenceBySentence

open APFSib.HeldRingWorld APFSib.Basement APFSib.NoneLeftOutOnTheChain

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

def knock (n : ℕ) : Hold (n+1) := ⟨1, fun _ => true, fun _ => true⟩

def twice (n : ℕ) : Word Fr n n :=
  Word.cons (Fr.hold (knock n)) (Word.cons (Fr.hold (knock n)) (Word.nil n))

def after (n : ℕ) (x : St n) : St n := (cknock (cknock x.1), x.2)

noncomputable def paid (n : ℕ) : Word Fr n n :=
  (drawAll (Finset.univ : Finset (Rd n)).toList).append (twice n)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ n, eps * (2 * n : ℕ) ≤ C n)

end APFAuditor.Reentry274
