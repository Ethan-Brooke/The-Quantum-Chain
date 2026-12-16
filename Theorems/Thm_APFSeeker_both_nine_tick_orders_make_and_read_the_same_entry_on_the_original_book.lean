/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_both_nine_tick_orders_make_and_read_the_same_entry_on_the_original_book
title: Nine first-way ticks use the same making and rereading under both timing choices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Nine first-way ticks use the same making and rereading under both timing choices. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_timings_of_one_first_way_making_leave_different_rows_at_the_same_place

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
  (the_rule_for_the_first_way_carries_a_pair_as_a_pair
   what_the_first_way_can_gain_on_a_pair_of_fields a_making_by_the_first_way_on_a_pair_of_fields)

theorem lapRun (x : Room) (u v : Wave) :
    Executes step first (carry x (pairF u v)) (carry x (pairF (lap u) v)) := by
  have k : left (pairF u v) = pairF (lap u) v := by
    unfold left lap
    rw [the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair]
  rw [← k]
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem twiceRun (x : Room) (u v : Wave) :
    Executes step twice (carry x (pairF u v)) (carry x (pairF (lap (lap u)) v)) :=
  (executes_append step _ _ _ _).mpr ⟨_,lapRun x u v,lapRun x _ v⟩

theorem runPulse (e b : Bool) :
    Executes step pulse (carry other (pairF (startOne e) (inbound b)))
      (both (closeOne (startOne e)) (inbound b)) := by
  let v := inbound b
  let u := startOne e
  let V := MarkGrid.tickField 1 u
  have k := the_rule_for_the_first_way_carries_a_pair_as_a_pair 1 u v
  have o := (what_the_first_way_can_gain_on_a_pair_of_fields spot false V v).mpr
    ⟨pulseOpen e,site,(inputs b).1⟩
  have m := a_making_by_the_first_way_on_a_pair_of_fields spot false V v
  have endStep := the_rule_for_the_first_way_carries_a_pair_as_a_pair 2 (keptOne u) v
  have last := the_rule_for_the_first_way_carries_a_pair_as_a_pair 0
    (MarkGrid.tickField 2 (keptOne u)) v
  have bit : book.1.1 key = true := by
    change Function.update other.1.1 key true key = true
    rw [Function.update_self]
  exact ⟨((other.1.1,pairF V v),other.2),⟨trivial,Prod.ext (Prod.ext rfl k.symm) rfl⟩,
    ((book.1.1,pairF (keptOne u) v),book.2),⟨o,Prod.ext (Prod.ext rfl m.symm) rfl⟩,
    _,⟨bit,rfl⟩, ((book.1.1,pairF (MarkGrid.tickField 2 (keptOne u)) v),book.2),
    ⟨trivial,Prod.ext (Prod.ext rfl endStep.symm) rfl⟩,_,⟨trivial,rfl⟩,
    Prod.ext (Prod.ext rfl last) rfl⟩

theorem runOffer (e b : Bool) :
    Executes step (offer e) (carry other (pairF beginOne (inbound b))) (entry e b) := by
  cases e
  · exact (executes_append step twice pulse _ _).mpr
      ⟨_,twiceRun other beginOne (inbound b),runPulse false b⟩
  · exact (executes_append step pulse twice _ _).mpr
      ⟨_,runPulse true b,twiceRun book (closeOne beginOne) (inbound b)⟩

end Seeker.Joint203
