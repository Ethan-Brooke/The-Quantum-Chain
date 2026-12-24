/-
name: APFAuditor_A_ring_has_an_owner_that_never_changes_exactly_when_each_step_leaves_it_or_takes_it_one_forward_turn_and_equal_stands_of_the_two_give_it_the_same_state
title: A ring has an owner that never changes exactly when each step leaves it or takes it one forward turn and equal stands of the two give it the same state
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 301 (Closet auditor/301), 23 December 2026, 14:02, her answer to Sib 671 and 672. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. identify, exactRoles: both ways, on the same ring, over all runs of steps.
 2. fiveFailure: the first of the five rings that hold the mirror fails the second condition.
note: It bears on record 263. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneStepOrNoneAndTheSameStateAtEqualStands
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow
import Definitions.Def_APFSib_WhoseRingItIs

set_option autoImplicit false

namespace APFAuditor.Roles301

open APFAuditor.Paths300 APFSib.WhoseRing APFSib.TheCalculussRing

open APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

theorem identify {z : Hist → Stand} (s : One z) (e : Ends z) : ∃ a b, Whose a b z := by
  let c : Stand → Stand → Stand := chart z
  have eq : ∀ h, c (pos h).1 (pos h).2 = z h := fun h => e _ _ (reach (pos h))
  have rel : Between c := by
    have hd : Direct z := ⟨s,fun p q r => congrArg bit (e p q r)⟩
    exact between hd (fun p r => e p [] r)
  have Istep : ∀ h, c (knock (pos h).1) (pos h).2 = z (true::h) := fun h => eq (true::h)
  have Ystep : ∀ h, c (pos h).1 (knock (pos h).2) = z (false::h) := fun h => eq (false::h)
  rcases four_and_no_fifth rel with q|q|q|q
  · refine ⟨false,false,fun h => ?_,fun h => ?_⟩
    · apply num_tells; simp only [Bool.false_eq_true,if_false,← Istep h,← eq h, q (knock (pos h).1) (pos h).2, q (pos h).1 (pos h).2]
    · apply num_tells; simp only [Bool.false_eq_true,if_false,← Ystep h,← eq h, q (pos h).1 (knock (pos h).2), q (pos h).1 (pos h).2]
  · refine ⟨true,false,fun h => ?_,fun h => ?_⟩
    · apply num_tells
      simp only [if_true,← Istep h,← eq h,turned_once, q (knock (pos h).1) (pos h).2, q (pos h).1 (pos h).2]; ring
    · apply num_tells; simp only [Bool.false_eq_true,if_false,← Ystep h,← eq h, q (pos h).1 (knock (pos h).2), q (pos h).1 (pos h).2]
  · refine ⟨false,true,fun h => ?_,fun h => ?_⟩
    · apply num_tells; simp only [Bool.false_eq_true,if_false,← Istep h,← eq h, q (knock (pos h).1) (pos h).2, q (pos h).1 (pos h).2]
    · apply num_tells
      simp only [if_true,← Ystep h,← eq h,turned_once, q (pos h).1 (knock (pos h).2), q (pos h).1 (pos h).2]; ring
  · refine ⟨true,true,fun h => ?_,fun h => ?_⟩
    · apply num_tells
      simp only [if_true,← Istep h,← eq h,turned_once, q (knock (pos h).1) (pos h).2, q (pos h).1 (pos h).2]; ring
    · apply num_tells
      simp only [if_true,← Ystep h,← eq h,turned_once, q (pos h).1 (knock (pos h).2), q (pos h).1 (pos h).2]; ring

theorem exactRoles (z : Hist → Stand) : (∃ a b, Whose a b z) ↔ One z ∧ Ends z := by
  refine ⟨?_,fun x => identify x.1 x.2⟩
  rintro ⟨a,b,w⟩
  constructor
  · intro x h
    cases x
    · rw [w.you_step]; cases b <;> simp
    · rw [w.I_step]; cases a <;> simp
  · intro p q same
    rw [it_goes_by_the_two w p,it_goes_by_the_two w q,same]

theorem fiveFailure : ¬ Ends (fun h => (APFSib.OneSentence.five h).1) := by
  intro e
  obtain ⟨_,b,w⟩ := identify (fun x h => (APFSib.OneSentence.five_rings_hold_the_mirror.2 x h).1) e
  exact the_five_are_nobodys_for_long ⟨b,w.you_step⟩

end APFAuditor.Roles301
