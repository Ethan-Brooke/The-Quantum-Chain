/-
name: APFBuilder_the_rebuilt_occupant_is_one_of_the_occupants_on_which_K1_as_Paper_5_asks_it_holds_so_what_that_theorem_takes_is_met_together
title: The rebuilt occupant is one of the occupants on which K1 as Paper 5 asks it holds, so what that theorem takes is met together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026 (MSG builder 612), on the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The rebuilt occupant (rows 4028 to 4031), whatever its held rings are made of and with any number of rings read against one more,
    meets everything that row 4051 takes. So K1 as Paper 5 asks it holds on it, and row 4051 is not empty.
note: It shows that the hypotheses of row 4051 can hold together. Row 4051 itself is said of every occupant, and not of this one alone. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_K1_as_Paper_5_asks_it_holds_on_every_occupant_of_B06_whose_context_is_held_rings_on_the_physical_objects_of_that_context_and_the_records_it_keeps
import Definitions.Def_APFBuilder_WhatACompletedClassReadsOnTheListedOutputsAndTheCompletedScoreOnASetOfKeptRecords
import Theorems.Thm_APFBuilder_two_rings_read_against_a_third_hold_a_signed_value_that_either_rings_own_step_turns_the_one_quarter_and_with_no_third_ring_there_is_none_but_nought

set_option autoImplicit false

namespace APFBuilder.K1Closed

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords

open APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFAuditor.Home275 APFBuilder.OccupantRebuilt

/-- **5. The hypotheses of 4 are met together.** The rebuilt occupant (rows 4028 to 4031), whatever its held rings are
made of, is one that 4 speaks of, with any number of rings read against one more. -/
theorem the_rebuilt_occupant_is_one_of_them (m : Made) (eps : NNReal) (C : ℕ → NNReal)
    (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g) (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) :
    K1Holds (completedScore (fun (t : TkM m eps C hC n) q => t.1 q) (tkM m eps C hC n) (fun _ => false) (kept n)
      (sufficientM m eps C hC n) (usesM m eps C hC n) (keptByFragments (Rec := Rec) keptFrag n (whole n).val.2)
      (eps : ℝ)) := by
  obtain ⟨_, h5, _, h7, h8⟩ := it_meets_B06 m eps C hC heps n hn
  exact (K1_on_every_occupant_of_B06 (stepM m) resource (calibration eps) C (DM m eps C hC) protocols (JM m eps C hC)
    (actualJointM m eps C hC) keptFrag (sufficientM m eps C hC) (usesM m eps C hC) (fun _ _ => True)
    (fun _ => (eps : ℝ)) h5 h7 h8 ⟨n, occupantM m eps C hC n⟩ (whole n) (sentences_1_to_4M m eps C hC n hn)
    (sentence_9M m eps C hC n) n (fun x => m.outs n x.1) (each_context_is_held_rings m eps C hC n)
    (fun r x => ⟨(m.act n (oneKnock r) x.1, x.2), (m.acts _ _ _).trans (one_knock_is_one r _)⟩)
    (tkM m eps C hC n) (fun _ => false)
    (fun i x h0 h1 => by
      rw [Bool.xor_false]
      exact (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n x.1)).2.2 h0 h1 i)
    (fun _ => trivial) (fun t _ => (none_is_left_out m eps C hC n).1 t)
    (the_holds_keep_the_table m eps C hC n _ (by
      rw [kept_is_drawn]
      change _ ⊆ (drawn (drawAll _)).image recOf
      rw [drawn_drawAll, Finset.toList_toFinset]
      exact subset_rfl))).2.2.2.1

end APFBuilder.K1Closed
