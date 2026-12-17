/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_home_test_reads_only_what_the_single_midpoint_entry_sends_for_every_joined_field
title: For arbitrary joined fields the direct home test depends only on the part sent by one midpoint entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: For arbitrary joined fields the direct home test depends only on the part sent by one midpoint entry. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AnOriginalHomeMakingAfterTheCommonProjection
import Theorems.Thm_APFSeeker_both_original_serving_trials_reach_the_four_arrivals_with_the_full_task_and_the_whole_bill

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

open APFPaper6.TwoWaysGrid
  (openFirstAt a_record_of_the_rule_for_the_second_way_changes_nothing_in_what_the_first_can_gain
   the_rule_for_the_second_way_carries_a_pair_as_a_pair a_making_by_the_second_way_on_a_pair_of_fields)

theorem sends (F : JField) (p : V3) :
    projected F p fifthPlace = (sent (F p middle).1,sent (F p middle).2) := by
  simp only [projected,madeF,TwoWaysGrid.madeSecondF,if_true]
  rfl

theorem uniqueInput (F : JField) (p : V3) (q : V3) :
    (projected F p q).1 = MarkGrid.onlyAt fifthPlace (sent (F p middle).1) q := by
  by_cases h : q = fifthPlace
  · subst q; rw [sends]; simp [MarkGrid.onlyAt]
  · simp [projected,madeF,TwoWaysGrid.madeSecondF,MarkGrid.onlyAt,h,zeroJ]

theorem fromMiddle (F : JField) :
    openFirstAt site true (terminalField F) ↔ sent (F site middle).1 ≠ blank := by
  rw [terminalField,
    a_record_of_the_rule_for_the_second_way_changes_nothing_in_what_the_first_can_gain]
  constructor
  · rintro ⟨q,h⟩ z
    change (projected F site q).1 ≠ blank at h
    rw [uniqueInput,z] at h
    simp [MarkGrid.onlyAt,blank] at h
  · intro h
    refine ⟨fifthPlace,?_⟩
    change (projected F site fifthPlace).1 ≠ blank
    rw [sends]
    exact h

theorem delivered (e b : Bool) :
    terminalField (joining e b).1.2 = (finish e).1.2 := by
  change tickSecond 0 (TwoWaysGrid.madeSecondF fifthPlace false
    (tickSecond 2 (pairF (shape e) (row b)))) = pairF (shape e) live
  rw [the_rule_for_the_second_way_carries_a_pair_as_a_pair,
    a_making_by_the_second_way_on_a_pair_of_fields,
    the_rule_for_the_second_way_carries_a_pair_as_a_pair]
  change pairF (shape e) (MarkGrid.tickField 0
    (MarkGrid.onlyAt fifthPlace (MarkWorld.partOn false (lastRow b fifthPlace)))) = _
  rw [atEdge]
  rfl

theorem directAnswer (e b : Bool) :
    openFirstAt site true (finish e).1.2 ↔ sent (answer e b).1 ≠ blank := by
  rw [← delivered e b]
  exact fromMiddle (joining e b).1.2

theorem signal (e b : Bool) :
    sent (answer e b).1 = if e then ⟨0,0,0,-512⟩ else blank := by
  rw [twoValues]
  cases e <;> rfl

theorem fieldGuard (e : Bool) :
    openFirstAt site true (finish e).1.2 ↔ e = true := by
  rw [directAnswer e true,signal]
  cases e <;> decide

end Seeker.Joint203
