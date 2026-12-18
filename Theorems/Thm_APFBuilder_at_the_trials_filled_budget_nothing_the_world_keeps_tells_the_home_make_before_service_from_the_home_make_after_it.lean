/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-18; not gated, not reviewed)
name: APFBuilder_at_the_trials_filled_budget_nothing_the_world_keeps_tells_the_home_make_before_service_from_the_home_make_after_it
title: At the trial's filled budget nothing the world keeps tells the home make before service from the home make
 after it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 596 (Closet 9063091, rows 2948 to 2990, pass 824), asking this seat to type its statement 5 on Seeker
 270's pair at the master, with three hypotheses to discharge: SameEnd, the union law for kept records, and Full at
 C = 1. The author to this seat, 2026-12-18 09:43 Pacific: "yes". Seeker 270's sameTotals (the home make after the
 keeper against the home make before service: one end room, the same three keys, 3ε each, both in the class). The
 one world's step (APFOne.step: a fragment runs and the next state is its action). The kept records of a word are
 those its fragments keep (APFPaper1.Continuation.keptByFragments_append). The one world's capacity at C is C plus
 the marks' capacity of the context, two for the two modulators.
status: RESEARCH. Theorems on landed definitions and results; no definition is added. Respects 1, which the
 Seeker's trial carries as Respects C, is discharged by the one world's own landed theorem
 (APFOne.each_distinction_of_the_one_world_is_fixed_by_what_can_follow, at C = 1).
statement: 0. At C = 1 each distinction of the one world is fixed by what can follow (Respects 1).
 1. Execution in the one world is deterministic: a word from one state reaches at most one state.
 2. The two orders of Seeker 270's pair end alike: from the source, the two words reach exactly the same states.
 3. The records a word keeps are those of its first part together with those of the rest.
 4. At C = 1 the pair's three keys fill the capacity of the two-modulator context exactly: three records, capacity
    three; and both orders are in the class.
 5. Sib 596's statement 5 on the trial: continued by any word, the two orders reach the same states, are in the
    class together, keep only the three keys when in it, and agree on every reading of the reached state and the
    records kept, however that reading depends on order.
note: The trial's world and source are supplied, and the timing is chosen, as in the Seeker's rows. This is one pair
 at one budget. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_completeness_at_capacity_nothing_after_one_end_tells_two_histories_apart_and_at_a_filled_capacity_no_record_of_the_difference_can_be_kept
import Theorems.Thm_APFSeeker_moving_one_home_make_to_the_finish_preserves_both_totals_and_the_entire_room
import Theorems.Thm_APFSeeker_the_unfiltered_hops_keep_the_three_original_keys_and_recording_both_directions_costs_five
import Theorems.Thm_APFPaper5_K2_the_three_closure_facts_derived
import Theorems.Thm_APFOne_in_the_one_world_each_distinction_is_fixed_by_what_can_follow_and_a_word_that_keeps_no_record_changes_no_record_of_the_grid_no_side_of_the_marks_and_no_distinction

set_option autoImplicit false

namespace APFBuilder.CompletenessOnTheTrial

open APFPaper1.Continuation APFOne
open APFOne.OccupiedFlight (charge)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Arrival255 (src)
open Seeker.Home263 (route)
open APFSib.CompletenessAtCapacity (SameEnd Full cardCal)

/-- 0. At C = 1 each distinction of the one world is fixed by what can follow. -/
theorem at_one_each_distinction_of_the_one_world_is_fixed_by_what_can_follow : Respects 1 :=
  fun g D x y h => each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl g D x y h

/-- 1. Execution in the one world is deterministic. -/
theorem a_word_of_the_one_world_reaches_at_most_one_state {g h : Ctx} (w : Word Fr g h) :
    ∀ (x : St g) (y y' : St h), Executes step w x y → Executes step w x y' → y = y' := by
  induction w with
  | nil a =>
    intro x y y' hy hy'
    exact hy.symm.trans hy'
  | cons f w ih =>
    intro x y y' hy hy'
    obtain ⟨t, ht, hw⟩ := hy
    obtain ⟨t', ht', hw'⟩ := hy'
    have e : t = t' := ht.2.trans ht'.2.symm
    subst e
    exact ih t y y' hw hw'

/-- 2. The two orders of Seeker 270's pair end alike from the source. -/
theorem the_home_make_before_and_after_service_end_alike (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) :
    SameEnd step ((route m true false).append Seeker.Write259.make) (route m true true) (src m) := by
  have h := Seeker.Persistence270.sameTotals C hc hr m
  obtain ⟨_, _, _, ha, hb, _, _⟩ := h
  intro y
  constructor
  · intro hy
    rw [a_word_of_the_one_world_reaches_at_most_one_state _ _ _ _ hy ha.1]
    exact hb.1
  · intro hy
    rw [a_word_of_the_one_world_reaches_at_most_one_state _ _ _ _ hy hb.1]
    exact ha.1

/-- 3. The records a word keeps are those of its first part together with those of the rest. -/
theorem the_records_kept_along_a_word_add (w : Word Fr gTwo gTwo) (k : Ctx) (u : Word Fr gTwo k) :
    resource gTwo ⟨k, w.append u⟩ = resource gTwo ⟨gTwo, w⟩ ∪ resource gTwo ⟨k, u⟩ :=
  keptByFragments_append keptFrag gTwo w u

/-- The capacity of the two-modulator context at C = 1 is three. -/
theorem the_capacity_at_one_is_three : cap 1 gTwo = 3 := by
  show (1 : NNReal) + APFMark.Words.cap gTwo.2 = 3
  norm_num [APFMark.Words.cap, APFMark.Inside.cap, APFMark.Listed.cap, APFMark.Inside.twoModulators]

/-- 4. At C = 1 the pair's three keys fill the capacity exactly, and both orders are in the class. -/
theorem at_one_the_three_keys_fill_the_capacity_and_both_orders_are_in_the_class (m : Memory) :
    resource gTwo ⟨gTwo, (route m true false).append Seeker.Write259.make⟩ = keys ∧
      resource gTwo ⟨gTwo, route m true true⟩ = keys ∧
      Full gTwo (resource gTwo ⟨gTwo, (route m true false).append Seeker.Write259.make⟩) (cap 1 gTwo) ∧
      InClass 1 gTwo (src m) ⟨gTwo, (route m true false).append Seeker.Write259.make⟩ ∧
      InClass 1 gTwo (src m) ⟨gTwo, route m true true⟩ := by
  have h := Seeker.Persistence270.sameTotals 1 le_rfl
    at_one_each_distinction_of_the_one_world_is_fixed_by_what_can_follow m
  obtain ⟨_, _, _, ha, hb, ia, ib⟩ := h
  have hka : resource gTwo ⟨gTwo, (route m true false).append Seeker.Write259.make⟩ = keys := ha.2.2.1
  have hkb : resource gTwo ⟨gTwo, route m true true⟩ = keys := hb.2.2.1
  refine ⟨hka, hkb, ?_, ia, ib⟩
  unfold Full
  rw [hka, the_capacity_at_one_is_three]
  exact Seeker.Fork240.basic

/-- 5. Sib 596's statement 5 on the trial. At the trial's filled budget, continued by any word, the two orders reach
the same states, are in the class together, keep only the three keys when in it, and agree on every reading of the
reached state and the records kept. -/
theorem at_the_trials_filled_budget_nothing_the_world_keeps_tells_the_two_orders_apart
    (m : Memory) {k : Ctx} (u : Word Fr gTwo k) :
    SameEnd step (((route m true false).append Seeker.Write259.make).append u) ((route m true true).append u)
        (src m) ∧
      (InClass 1 gTwo (src m) ⟨k, ((route m true false).append Seeker.Write259.make).append u⟩ ↔
        InClass 1 gTwo (src m) ⟨k, (route m true true).append u⟩) ∧
      (InClass 1 gTwo (src m) ⟨k, ((route m true false).append Seeker.Write259.make).append u⟩ →
        resource gTwo ⟨k, ((route m true false).append Seeker.Write259.make).append u⟩ = keys ∧
          resource gTwo ⟨k, (route m true true).append u⟩ = keys) ∧
      (∀ ρ : St k → Finset (Rec gTwo) → Prop,
        (∃ z, Executes step (((route m true false).append Seeker.Write259.make).append u) (src m) z ∧
            ρ z (resource gTwo ⟨k, ((route m true false).append Seeker.Write259.make).append u⟩)) ↔
          (∃ z, Executes step ((route m true true).append u) (src m) z ∧
            ρ z (resource gTwo ⟨k, (route m true true).append u⟩))) := by
  obtain ⟨hka, hkb, hfull, -, -⟩ := at_one_the_three_keys_fill_the_capacity_and_both_orders_are_in_the_class m
  have hend := the_home_make_before_and_after_service_end_alike 1 le_rfl
    at_one_each_distinction_of_the_one_world_is_fixed_by_what_can_follow m
  have hrec : resource gTwo ⟨gTwo, (route m true false).append Seeker.Write259.make⟩ =
      resource gTwo ⟨gTwo, route m true true⟩ := hka.trans hkb.symm
  obtain ⟨hE, hC, hK, hρ⟩ :=
    APFSib.CompletenessAtCapacity.at_a_filled_capacity_nothing_the_world_keeps_tells_two_histories_with_one_end_apart
      step resource (cap 1) (src m) ((route m true false).append Seeker.Write259.make) (route m true true) hend hrec
      the_records_kept_along_a_word_add hfull k u
  refine ⟨hE, hC, fun hin => ?_, hρ⟩
  obtain ⟨h1, h2⟩ := hK hin
  exact ⟨h1.trans hka, h2.trans hka⟩

end APFBuilder.CompletenessOnTheTrial
