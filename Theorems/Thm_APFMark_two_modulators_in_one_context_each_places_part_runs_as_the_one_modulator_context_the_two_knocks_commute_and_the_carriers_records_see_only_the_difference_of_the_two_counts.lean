/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
title: Two modulators at two places of one context: each place's part of a state runs as the one-modulator context and the other part is left as drawn; the two knocks can be taken in either order; each is one wire; a knock of one place changes no side of the other; and the carrier's records see only the difference of the two counts of knocks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 13:55 Pacific time: "proceed". A direction. No ruling. Target T4 of
 THE ONE PLAN, in the plan's words: "Two modulators at two places of one context: do their actions
 commute, and what do they generate." The map's edge M2, from the seeker seat's CHAIN_MAP.json as read on
 2026-11-26, claim: "Construct actions of either original subsystem in the very composite used." and its
 one premise: "Well-defined unital maps, commuting images, generation and signed orientation agreement."
 CONSULTED FIRST. This seat's passes 204, 207, 208 and 209 and the first file of this pass; the carrier
 files of 2026-11-13 (the definitions of the four records and the two cross terms, in full); Sib's
 message 012 of 13:58. NOT CONSULTED: the seeker seat's Lean for edge M2; the codebank; the papers.
status: every theorem is said of SUPPLIED data: the context of two (this pass), the wires (pass 204), the
 world with wires as its processes (pass 208), the readings as signs and the carrier (pass 207). THIS IS
 NOT EDGE M2. M2 speaks of the original subsystems of the seeker seat's composite, and none of those
 objects is in this tree. What is shown is the shape of M2's premise in a supplied context: two actions
 in one context, each the image of the one-modulator knock, that commute. Of "signed orientation
 agreement" nothing is shown. PART 6 carries the failure of the first file of this pass into this
 context: under the wired world's admission neither knock can follow any state. In this world the clause
 on use is met by fiat. Nothing is derived from the declared inputs.
statement: PART 1. A state of the context of two is fixed by its two parts; each feed-back and each ring
 step runs its own part as the one-modulator context and leaves the other part; so does each knock, and
 any number of knocks. PART 2. The two knocks can be taken in either order, any number of each. PART 3.
 Each knock is one wire and no protocol; both, one after the other, make the same state in either order.
 PART 4. Each place's side is the side of its part; a knock of one place changes no side of the other;
 with both records kept no knock changes a side. PART 5. Said of two settled modulators: the same number
 of further knocks of each changes none of the carrier's four records, and one, two or three knocks of
 one alone change a cross term; the same in the one context. PART 6. With its ring settled a knock of a
 place changes what can follow; and neither knock can follow any state.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that edge M2 holds.
-/
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Theorems.Thm_APFMark_under_the_wired_worlds_admission_a_knock_can_follow_no_state_nor_can_a_step_of_the_ring_and_the_feed_back_cannot_follow_twice_running_so_the_wave_is_no_run_of_steps_that_can_follow
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFMark.Wired

open LawsOfForm
open APFMark.Inside (Wire runWire drawCell thenWire knockWire knockIn cellIn modulator readsCell
  feedBack ringWireIn twoModulators firstRingWire secondRingWire firstCellIn secondCellIn knockFirst
  knockSecond knockFirstWire knockSecondWire firstOf secondOf twoAsHeld)

/-! ## Part 1. Each place's part runs as the one-modulator context -/

/-- A state of the context of two is fixed by its two parts. -/
theorem a_state_of_the_context_of_two_is_fixed_by_its_two_parts (z z' : St twoModulators)
    (h1 : firstOf z = firstOf z') (h2 : secondOf z = secondOf z') : z = z' := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i
    · exact congrFun (congrArg Prod.fst h1) 0
    · exact congrFun (congrArg Prod.fst h2) 0
  · have hj18 : j.val < 18 := j.isLt
    by_cases hj : j.val < 9
    · exact congrFun (congrArg Prod.snd h1) (⟨j.val, hj⟩ : Fin 9)
    · have hlt : j.val - 9 < 9 := by omega
      have e : (⟨j.val - 9 + 9, Nat.add_lt_add_right hlt 9⟩ : Fin 18) = j := Fin.ext (by
        show j.val - 9 + 9 = j.val
        omega)
      have h := congrFun (congrArg Prod.snd h2) (⟨j.val - 9, hlt⟩ : Fin 9)
      have h' : z.2 (⟨j.val - 9 + 9, Nat.add_lt_add_right hlt 9⟩ : Fin 18) =
          z'.2 (⟨j.val - 9 + 9, Nat.add_lt_add_right hlt 9⟩ : Fin 18) := h
      rw [e] at h'
      exact h'

/-- The first place's feed-back runs the first part as the one-modulator context's feed-back and leaves
the second part as drawn. -/
theorem the_first_feed_back_runs_the_first_part_and_leaves_the_second (z : St twoModulators) :
    firstOf (runWire twoModulators.dims (feedBack twoModulators 0 0) z) =
        runWire modulator.dims (feedBack modulator 0 0) (firstOf z) ∧
      secondOf (runWire twoModulators.dims (feedBack twoModulators 0 0) z) = secondOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- A step of the first place's ring runs the first part as the one-modulator context's ring step and
leaves the second part as drawn. -/
theorem a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second (z : St twoModulators) :
    firstOf (runWire twoModulators.dims (firstRingWire firstCellIn) z) =
        runWire modulator.dims (ringWireIn cellIn) (firstOf z) ∧
      secondOf (runWire twoModulators.dims (firstRingWire firstCellIn) z) = secondOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- The second place's feed-back runs the second part and leaves the first. -/
theorem the_second_feed_back_runs_the_second_part_and_leaves_the_first (z : St twoModulators) :
    secondOf (runWire twoModulators.dims (feedBack twoModulators 1 9) z) =
        runWire modulator.dims (feedBack modulator 0 0) (secondOf z) ∧
      firstOf (runWire twoModulators.dims (feedBack twoModulators 1 9) z) = firstOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- A step of the second place's ring runs the second part and leaves the first. -/
theorem a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first
    (z : St twoModulators) :
    secondOf (runWire twoModulators.dims (secondRingWire secondCellIn) z) =
        runWire modulator.dims (ringWireIn cellIn) (secondOf z) ∧
      firstOf (runWire twoModulators.dims (secondRingWire secondCellIn) z) = firstOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- Any number of steps of the first ring run the first part and leave the second. -/
theorem steps_of_the_first_ring_run_the_first_part_and_leave_the_second (n : Nat)
    (z : St twoModulators) :
    firstOf ((runWire twoModulators.dims (firstRingWire firstCellIn))^[n] z) =
        (runWire modulator.dims (ringWireIn cellIn))^[n] (firstOf z) ∧
      secondOf ((runWire twoModulators.dims (firstRingWire firstCellIn))^[n] z) = secondOf z := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : (runWire twoModulators.dims (firstRingWire firstCellIn))^[n + 1] z =
        runWire twoModulators.dims (firstRingWire firstCellIn)
          ((runWire twoModulators.dims (firstRingWire firstCellIn))^[n] z) :=
      Function.iterate_succ_apply' _ n z
    have ht : (runWire modulator.dims (ringWireIn cellIn))^[n + 1] (firstOf z) =
        runWire modulator.dims (ringWireIn cellIn)
          ((runWire modulator.dims (ringWireIn cellIn))^[n] (firstOf z)) :=
      Function.iterate_succ_apply' _ n (firstOf z)
    have hk := a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second
      ((runWire twoModulators.dims (firstRingWire firstCellIn))^[n] z)
    exact ⟨(congrArg firstOf hs).trans (hk.1.trans
        ((congrArg (runWire modulator.dims (ringWireIn cellIn)) ih.1).trans ht.symm)),
      (congrArg secondOf hs).trans (hk.2.trans ih.2)⟩

/-- Any number of steps of the second ring run the second part and leave the first. -/
theorem steps_of_the_second_ring_run_the_second_part_and_leave_the_first (n : Nat)
    (z : St twoModulators) :
    secondOf ((runWire twoModulators.dims (secondRingWire secondCellIn))^[n] z) =
        (runWire modulator.dims (ringWireIn cellIn))^[n] (secondOf z) ∧
      firstOf ((runWire twoModulators.dims (secondRingWire secondCellIn))^[n] z) = firstOf z := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : (runWire twoModulators.dims (secondRingWire secondCellIn))^[n + 1] z =
        runWire twoModulators.dims (secondRingWire secondCellIn)
          ((runWire twoModulators.dims (secondRingWire secondCellIn))^[n] z) :=
      Function.iterate_succ_apply' _ n z
    have ht : (runWire modulator.dims (ringWireIn cellIn))^[n + 1] (secondOf z) =
        runWire modulator.dims (ringWireIn cellIn)
          ((runWire modulator.dims (ringWireIn cellIn))^[n] (secondOf z)) :=
      Function.iterate_succ_apply' _ n (secondOf z)
    have hk := a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first
      ((runWire twoModulators.dims (secondRingWire secondCellIn))^[n] z)
    exact ⟨(congrArg secondOf hs).trans (hk.1.trans
        ((congrArg (runWire modulator.dims (ringWireIn cellIn)) ih.1).trans ht.symm)),
      (congrArg firstOf hs).trans (hk.2.trans ih.2)⟩

/-- A knock of the first place is the one-modulator knock of the first part, and leaves the second
part as drawn. -/
theorem a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (z : St twoModulators) :
    firstOf (knockFirst z) = knockIn cellIn (firstOf z) ∧ secondOf (knockFirst z) = secondOf z := by
  have hr := steps_of_the_first_ring_run_the_first_part_and_leave_the_second 4
    (runWire twoModulators.dims (feedBack twoModulators 0 0) z)
  have hf := the_first_feed_back_runs_the_first_part_and_leaves_the_second z
  exact ⟨hr.1.trans (congrArg ((runWire modulator.dims (ringWireIn cellIn))^[4]) hf.1),
    hr.2.trans hf.2⟩

/-- A knock of the second place is the one-modulator knock of the second part, and leaves the first
part as drawn. -/
theorem a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (z : St twoModulators) :
    secondOf (knockSecond z) = knockIn cellIn (secondOf z) ∧
      firstOf (knockSecond z) = firstOf z := by
  have hr := steps_of_the_second_ring_run_the_second_part_and_leave_the_first 4
    (runWire twoModulators.dims (feedBack twoModulators 1 9) z)
  have hf := the_second_feed_back_runs_the_second_part_and_leaves_the_first z
  exact ⟨hr.1.trans (congrArg ((runWire modulator.dims (ringWireIn cellIn))^[4]) hf.1),
    hr.2.trans hf.2⟩

/-- Any number of knocks of the first place. -/
theorem knocks_of_the_first_place_are_knocks_of_its_part_and_leave_the_other_part (m : Nat)
    (z : St twoModulators) :
    firstOf (knockFirst^[m] z) = (knockIn cellIn)^[m] (firstOf z) ∧
      secondOf (knockFirst^[m] z) = secondOf z := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hs : knockFirst^[m + 1] z = knockFirst (knockFirst^[m] z) :=
      Function.iterate_succ_apply' _ m z
    have ht : (knockIn cellIn)^[m + 1] (firstOf z) = knockIn cellIn ((knockIn cellIn)^[m] (firstOf z)) :=
      Function.iterate_succ_apply' _ m (firstOf z)
    have hk := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (knockFirst^[m] z)
    exact ⟨(congrArg firstOf hs).trans (hk.1.trans ((congrArg (knockIn cellIn) ih.1).trans ht.symm)),
      (congrArg secondOf hs).trans (hk.2.trans ih.2)⟩

/-- Any number of knocks of the second place. -/
theorem knocks_of_the_second_place_are_knocks_of_its_part_and_leave_the_other_part (n : Nat)
    (z : St twoModulators) :
    secondOf (knockSecond^[n] z) = (knockIn cellIn)^[n] (secondOf z) ∧
      firstOf (knockSecond^[n] z) = firstOf z := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : knockSecond^[n + 1] z = knockSecond (knockSecond^[n] z) :=
      Function.iterate_succ_apply' _ n z
    have ht : (knockIn cellIn)^[n + 1] (secondOf z) =
        knockIn cellIn ((knockIn cellIn)^[n] (secondOf z)) :=
      Function.iterate_succ_apply' _ n (secondOf z)
    have hk := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (knockSecond^[n] z)
    exact ⟨(congrArg secondOf hs).trans (hk.1.trans ((congrArg (knockIn cellIn) ih.1).trans ht.symm)),
      (congrArg firstOf hs).trans (hk.2.trans ih.2)⟩

/-! ## Part 2. The two knocks can be taken in either order -/

/-- The two knocks can be taken in either order: the state made is the same. -/
theorem the_two_knocks_can_be_taken_in_either_order (z : St twoModulators) :
    knockFirst (knockSecond z) = knockSecond (knockFirst z) := by
  have a1 := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (knockSecond z)
  have a2 := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z
  have b1 := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (knockFirst z)
  have b2 := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z
  exact a_state_of_the_context_of_two_is_fixed_by_its_two_parts _ _
    (a1.1.trans ((congrArg (knockIn cellIn) a2.2).trans (b1.2.trans b2.1).symm))
    (a1.2.trans (a2.1.trans ((congrArg (knockIn cellIn) b2.2).symm.trans b1.1.symm)))

/-- Any number of knocks of each can be taken in either order. -/
theorem any_number_of_knocks_of_each_can_be_taken_in_either_order (m n : Nat)
    (z : St twoModulators) :
    knockFirst^[m] (knockSecond^[n] z) = knockSecond^[n] (knockFirst^[m] z) :=
  (Function.Commute.iterate_iterate (f := knockFirst) (g := knockSecond)
    the_two_knocks_can_be_taken_in_either_order m n) z

/-- The two parts after knocks of both places: each part has had its own knocks and no others. -/
theorem the_two_parts_after_knocks_of_both_places (m n : Nat) (z : St twoModulators) :
    firstOf (knockFirst^[m] (knockSecond^[n] z)) = (knockIn cellIn)^[m] (firstOf z) ∧
      secondOf (knockFirst^[m] (knockSecond^[n] z)) = (knockIn cellIn)^[n] (secondOf z) := by
  have a := knocks_of_the_first_place_are_knocks_of_its_part_and_leave_the_other_part m
    (knockSecond^[n] z)
  have b := knocks_of_the_second_place_are_knocks_of_its_part_and_leave_the_other_part n z
  exact ⟨a.1.trans (congrArg ((knockIn cellIn)^[m]) b.2), a.2.trans b.1⟩

/-! ## Part 3. Each knock is one wire -/

/-- Each knock is one wire of the context of two. -/
theorem each_knock_is_one_wire_of_the_context_of_two (z : St twoModulators) :
    runWire twoModulators.dims knockFirstWire z = knockFirst z ∧
      runWire twoModulators.dims knockSecondWire z = knockSecond z :=
  ⟨(one_wire_after_another_is_a_wire twoModulators.dims (feedBack twoModulators 0 0) _ z).trans
      ((one_wire_after_another_is_a_wire twoModulators.dims (firstRingWire firstCellIn) _ _).trans
        ((one_wire_after_another_is_a_wire twoModulators.dims (firstRingWire firstCellIn) _
          _).trans
          (one_wire_after_another_is_a_wire twoModulators.dims (firstRingWire firstCellIn)
            (firstRingWire firstCellIn) _))),
    (one_wire_after_another_is_a_wire twoModulators.dims (feedBack twoModulators 1 9) _ z).trans
      ((one_wire_after_another_is_a_wire twoModulators.dims (secondRingWire secondCellIn) _
        _).trans
        ((one_wire_after_another_is_a_wire twoModulators.dims (secondRingWire secondCellIn) _
          _).trans
          (one_wire_after_another_is_a_wire twoModulators.dims (secondRingWire secondCellIn)
            (secondRingWire secondCellIn) _)))⟩

/-- Neither knock is a protocol: a protocol sets something beside a listed cell, and a knock leaves
both listed cells as they are. -/
theorem neither_knock_of_the_context_of_two_is_a_protocol :
    knockFirstWire ∉ protocols twoModulators ∧ knockSecondWire ∉ protocols twoModulators := by
  constructor
  · rintro ⟨r, h⟩
    have h0 : knockFirstWire.1 0 = (APFMark.Inside.prWire twoModulators.dims r).1 0 :=
      congrFun (congrArg Prod.fst h) 0
    have h1 : knockFirstWire.1 0 = Expr.var 0 := rfl
    rw [h1] at h0
    exact Expr.noConfusion h0
  · rintro ⟨r, h⟩
    have h0 : knockSecondWire.1 0 = (APFMark.Inside.prWire twoModulators.dims r).1 0 :=
      congrFun (congrArg Prod.fst h) 0
    have h1 : knockSecondWire.1 0 = Expr.var 0 := rfl
    rw [h1] at h0
    exact Expr.noConfusion h0

/-- The two knocks one after the other are one wire, and either order makes the same state. -/
theorem the_two_knocks_one_after_the_other_are_one_wire_and_either_order_makes_the_same_state
    (z : St twoModulators) :
    runWire twoModulators.dims (thenWire twoModulators.dims knockSecondWire knockFirstWire) z =
        knockFirst (knockSecond z) ∧
      runWire twoModulators.dims (thenWire twoModulators.dims knockFirstWire knockSecondWire) z =
        knockFirst (knockSecond z) := by
  have e1 := one_wire_after_another_is_a_wire twoModulators.dims knockSecondWire knockFirstWire z
  have e2 := one_wire_after_another_is_a_wire twoModulators.dims knockFirstWire knockSecondWire z
  have k1 := (each_knock_is_one_wire_of_the_context_of_two z).1
  have k2 := (each_knock_is_one_wire_of_the_context_of_two z).2
  refine ⟨e1.trans ((congrArg (runWire twoModulators.dims knockFirstWire) k2).trans
      (each_knock_is_one_wire_of_the_context_of_two (knockSecond z)).1), ?_⟩
  exact e2.trans ((congrArg (runWire twoModulators.dims knockSecondWire) k1).trans
    ((each_knock_is_one_wire_of_the_context_of_two (knockFirst z)).2.trans
      (the_two_knocks_can_be_taken_in_either_order z).symm))

/-! ## Part 4. Sides -/

/-- Each place's side is the side of its part in the one-modulator context. -/
theorem the_side_of_each_place_is_the_side_of_its_part (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 0 z =
        sideAt modulator.dims modulator.content 0 (firstOf z) ∧
      sideAt twoModulators.dims twoModulators.content 1 z =
        sideAt modulator.dims modulator.content 0 (secondOf z) := ⟨rfl, rfl⟩

/-- A knock of one place changes no side of the other, held or not. -/
theorem a_knock_of_one_place_changes_no_side_of_the_other (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 1 (knockFirst z) =
        sideAt twoModulators.dims twoModulators.content 1 z ∧
      sideAt twoModulators.dims twoModulators.content 0 (knockSecond z) =
        sideAt twoModulators.dims twoModulators.content 0 z :=
  ⟨((the_side_of_each_place_is_the_side_of_its_part (knockFirst z)).2.trans
      (congrArg (sideAt modulator.dims modulator.content 0)
        (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).2)).trans
      (the_side_of_each_place_is_the_side_of_its_part z).2.symm,
    ((the_side_of_each_place_is_the_side_of_its_part (knockSecond z)).1.trans
      (congrArg (sideAt modulator.dims modulator.content 0)
        (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z).2)).trans
      (the_side_of_each_place_is_the_side_of_its_part z).1.symm⟩

/-- With both places' records kept, both sides stay marked through any number of knocks of each. -/
theorem with_both_records_kept_both_sides_stay_marked_through_the_knocks (z : St twoModulators)
    (h0 : value (z.1 0) = true) (h1 : value (z.1 1) = true) (m n : Nat) :
    sideAt twoModulators.dims twoModulators.content 0 (knockFirst^[m] (knockSecond^[n] z)) = true ∧
      sideAt twoModulators.dims twoModulators.content 1 (knockFirst^[m] (knockSecond^[n] z)) =
        true := by
  have hp := the_two_parts_after_knocks_of_both_places m n z
  have hs := the_side_of_each_place_is_the_side_of_its_part (knockFirst^[m] (knockSecond^[n] z))
  exact ⟨hs.1.trans ((congrArg (sideAt modulator.dims modulator.content 0) hp.1).trans
      (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn (firstOf z)
        h0 m)),
    hs.2.trans ((congrArg (sideAt modulator.dims modulator.content 0) hp.2).trans
      (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn
        (secondOf z) h1 n))⟩

/-! ## Part 5. The carrier's records see only the difference of the two counts -/

/-- Said of two settled modulators: the same number of further knocks of each changes none of the
carrier's four records. -/
theorem the_same_number_of_further_knocks_of_each_changes_none_of_the_carriers_records
    (z1 z2 : St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) (m n k : Nat) :
    APFPaper5.K3.recA (twoAsHeld ((knockIn cellIn)^[m + k] z1) ((knockIn cellIn)^[n + k] z2)) =
        APFPaper5.K3.recA (twoAsHeld ((knockIn cellIn)^[m] z1) ((knockIn cellIn)^[n] z2)) ∧
      APFPaper5.K3.recB (twoAsHeld ((knockIn cellIn)^[m + k] z1) ((knockIn cellIn)^[n + k] z2)) =
        APFPaper5.K3.recB (twoAsHeld ((knockIn cellIn)^[m] z1) ((knockIn cellIn)^[n] z2)) ∧
      APFPaper5.K3.recSum (twoAsHeld ((knockIn cellIn)^[m + k] z1) ((knockIn cellIn)^[n + k] z2)) =
        APFPaper5.K3.recSum (twoAsHeld ((knockIn cellIn)^[m] z1) ((knockIn cellIn)^[n] z2)) ∧
      APFPaper5.K3.recQuarter
          (twoAsHeld ((knockIn cellIn)^[m + k] z1) ((knockIn cellIn)^[n + k] z2)) =
        APFPaper5.K3.recQuarter (twoAsHeld ((knockIn cellIn)^[m] z1) ((knockIn cellIn)^[n] z2)) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have e1 : (knockIn cellIn)^[m + (k + 1)] z1 = knockIn cellIn ((knockIn cellIn)^[m + k] z1) :=
      Function.iterate_succ_apply' _ (m + k) z1
    have e2 : (knockIn cellIn)^[n + (k + 1)] z2 = knockIn cellIn ((knockIn cellIn)^[n + k] z2) :=
      Function.iterate_succ_apply' _ (n + k) z2
    have hb := APFMark.Inside.knocking_both_modulators_changes_none_of_the_carriers_records
      ((knockIn cellIn)^[m + k] z1) ((knockIn cellIn)^[n + k] z2)
      (APFMark.Inside.with_the_ring_settled_knocks_leave_it_settled (m + k) z1 h1)
      (APFMark.Inside.with_the_ring_settled_knocks_leave_it_settled (n + k) z2 h2)
    rw [e1, e2]
    exact ⟨hb.1.trans ih.1, hb.2.1.trans ih.2.1, hb.2.2.1.trans ih.2.2.1,
      hb.2.2.2.trans ih.2.2.2⟩

/-- Said of two settled modulators: one, two or three knocks of one alone change a cross term of the
carrier. -/
theorem one_two_or_three_knocks_of_one_alone_change_a_cross_term (z1 z2 : St modulator)
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) (d : Nat) (hd0 : 0 < d) (hd4 : d < 4) :
    APFPaper5.K3.crossRe (twoAsHeld z1 ((knockIn cellIn)^[d] z2)) ≠
        APFPaper5.K3.crossRe (twoAsHeld z1 z2) ∨
      APFPaper5.K3.crossIm (twoAsHeld z1 ((knockIn cellIn)^[d] z2)) ≠
        APFPaper5.K3.crossIm (twoAsHeld z1 z2) := by
  have s1 := APFMark.Inside.with_the_ring_settled_knocks_leave_it_settled 1 z2 h2
  have s2 := APFMark.Inside.with_the_ring_settled_knocks_leave_it_settled 2 z2 h2
  have t1 := APFMark.Inside.knocking_one_modulator_alone_turns_the_cross_terms z1 z2 h2
  have t2 := APFMark.Inside.knocking_one_modulator_alone_turns_the_cross_terms z1
    ((knockIn cellIn)^[1] z2) s1
  have t3 := APFMark.Inside.knocking_one_modulator_alone_turns_the_cross_terms z1
    ((knockIn cellIn)^[2] z2) s2
  have nz := APFMark.Inside.the_cross_terms_of_two_modulators_are_never_both_nought z1 z2
  have c1 : (knockIn cellIn)^[1] z2 = knockIn cellIn z2 := rfl
  have c2 : (knockIn cellIn)^[2] z2 = knockIn cellIn ((knockIn cellIn)^[1] z2) := rfl
  have c3 : (knockIn cellIn)^[3] z2 = knockIn cellIn ((knockIn cellIn)^[2] z2) := rfl
  rw [c1] at t2
  rw [c2, c1] at t3
  by_contra hn
  obtain ⟨hre, him⟩ := not_or.mp hn
  have hre' := not_not.mp hre
  have him' := not_not.mp him
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl
  · rw [c1] at hre' him'
    rcases nz with h | h
    · apply h
      linarith [t1.1, t1.2]
    · apply h
      linarith [t1.1, t1.2]
  · rw [c2, c1] at hre' him'
    rcases nz with h | h
    · apply h
      linarith [t1.1, t1.2, t2.1, t2.2]
    · apply h
      linarith [t1.1, t1.2, t2.1, t2.2]
  · rw [c3, c2, c1] at hre' him'
    rcases nz with h | h
    · apply h
      linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
    · apply h
      linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- In the one context, with both rings settled: the same number of further knocks of each place
changes none of the carrier's four records, read from the two parts. -/
theorem in_one_context_the_carriers_records_see_only_the_difference_of_the_two_counts
    (z : St twoModulators) (h1 : APFPaper5.K1.SideAndRing.held (readsCell (firstOf z)))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell (secondOf z))) (m n k : Nat) :
    APFPaper5.K3.recA (twoAsHeld (firstOf (knockFirst^[m + k] (knockSecond^[n + k] z)))
          (secondOf (knockFirst^[m + k] (knockSecond^[n + k] z)))) =
        APFPaper5.K3.recA (twoAsHeld (firstOf (knockFirst^[m] (knockSecond^[n] z)))
          (secondOf (knockFirst^[m] (knockSecond^[n] z)))) ∧
      APFPaper5.K3.recB (twoAsHeld (firstOf (knockFirst^[m + k] (knockSecond^[n + k] z)))
          (secondOf (knockFirst^[m + k] (knockSecond^[n + k] z)))) =
        APFPaper5.K3.recB (twoAsHeld (firstOf (knockFirst^[m] (knockSecond^[n] z)))
          (secondOf (knockFirst^[m] (knockSecond^[n] z)))) ∧
      APFPaper5.K3.recSum (twoAsHeld (firstOf (knockFirst^[m + k] (knockSecond^[n + k] z)))
          (secondOf (knockFirst^[m + k] (knockSecond^[n + k] z)))) =
        APFPaper5.K3.recSum (twoAsHeld (firstOf (knockFirst^[m] (knockSecond^[n] z)))
          (secondOf (knockFirst^[m] (knockSecond^[n] z)))) ∧
      APFPaper5.K3.recQuarter (twoAsHeld (firstOf (knockFirst^[m + k] (knockSecond^[n + k] z)))
          (secondOf (knockFirst^[m + k] (knockSecond^[n + k] z)))) =
        APFPaper5.K3.recQuarter (twoAsHeld (firstOf (knockFirst^[m] (knockSecond^[n] z)))
          (secondOf (knockFirst^[m] (knockSecond^[n] z)))) := by
  have p1 := the_two_parts_after_knocks_of_both_places (m + k) (n + k) z
  have p2 := the_two_parts_after_knocks_of_both_places m n z
  rw [p1.1, p1.2, p2.1, p2.2]
  exact the_same_number_of_further_knocks_of_each_changes_none_of_the_carriers_records
    (firstOf z) (secondOf z) h1 h2 m n k

/-- In the one context, with the second ring settled: one, two or three knocks of the second place
alone change a cross term of the carrier, read from the two parts. -/
theorem in_one_context_one_two_or_three_knocks_of_one_place_alone_change_a_cross_term
    (z : St twoModulators) (h2 : APFPaper5.K1.SideAndRing.held (readsCell (secondOf z)))
    (d : Nat) (hd0 : 0 < d) (hd4 : d < 4) :
    APFPaper5.K3.crossRe (twoAsHeld (firstOf (knockSecond^[d] z)) (secondOf (knockSecond^[d] z))) ≠
        APFPaper5.K3.crossRe (twoAsHeld (firstOf z) (secondOf z)) ∨
      APFPaper5.K3.crossIm (twoAsHeld (firstOf (knockSecond^[d] z)) (secondOf (knockSecond^[d] z))) ≠
        APFPaper5.K3.crossIm (twoAsHeld (firstOf z) (secondOf z)) := by
  have p := knocks_of_the_second_place_are_knocks_of_its_part_and_leave_the_other_part d z
  rw [p.1, p.2]
  exact one_two_or_three_knocks_of_one_alone_change_a_cross_term (firstOf z) (secondOf z) h2 d
    hd0 hd4

/-! ## Part 6. What can follow -/

/-- With the first ring settled, a knock of the first place changes what can follow. -/
theorem in_one_context_with_its_ring_settled_a_knock_of_a_place_changes_what_can_follow
    (z : St twoModulators) (h1 : APFPaper5.K1.SideAndRing.held (readsCell (firstOf z))) :
    follows twoModulators z ≠ follows twoModulators (knockFirst z) := by
  intro h
  obtain ⟨_, hv⟩ :=
    (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell twoModulators
      z (knockFirst z)).mp h
  have hp := (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1
  rcases with_the_ring_settled_a_knock_changes_one_of_the_two_outputs (firstOf z) h1 with hc | hc
  · apply hc
    rw [← hp]
    exact (hv (4 : Fin 18)).symm
  · apply hc
    rw [← hp]
    exact (hv (8 : Fin 18)).symm

/-- Under the wired world's admission neither knock can follow any state of the context of two. -/
theorem in_one_context_neither_knock_can_follow_any_state (z : St twoModulators) :
    ¬ follows twoModulators z knockFirstWire ∧ ¬ follows twoModulators z knockSecondWire := by
  have k := each_knock_is_one_wire_of_the_context_of_two z
  have p1 := (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1
  have p2 := (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1
  constructor
  · intro h
    have a0 : value ((knockFirst z).2 (0 : Fin 18)) = true :=
      (congrArg (fun y : St twoModulators => value (y.2 (0 : Fin 18))) k.1).symm.trans
        (h.2 (0 : Fin 18))
    have a1 : value ((knockFirst z).2 (1 : Fin 18)) = true :=
      (congrArg (fun y : St twoModulators => value (y.2 (1 : Fin 18))) k.1).symm.trans
        (h.2 (1 : Fin 18))
    apply after_a_knock_given_the_cell_two_cells_are_never_both_marked (firstOf z)
    rw [← p1]
    exact ⟨a0, a1⟩
  · intro h
    have a0 : value ((knockSecond z).2 (9 : Fin 18)) = true :=
      (congrArg (fun y : St twoModulators => value (y.2 (9 : Fin 18))) k.2).symm.trans
        (h.2 (9 : Fin 18))
    have a1 : value ((knockSecond z).2 (10 : Fin 18)) = true :=
      (congrArg (fun y : St twoModulators => value (y.2 (10 : Fin 18))) k.2).symm.trans
        (h.2 (10 : Fin 18))
    apply after_a_knock_given_the_cell_two_cells_are_never_both_marked (secondOf z)
    rw [← p2]
    exact ⟨a0, a1⟩

end APFMark.Wired
