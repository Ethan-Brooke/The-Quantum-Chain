/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_the_occupants_own_step_turns_every_raw_forms_number_by_exactly_i_so_the_raw_form_is_left_as_it_is_up_to_the_one_common_phase_and_n_knocks_turn_it_by_i_to_the_n
title: The occupant's own step turns every raw form's number by exactly i. So the raw form is left as it is up to
 the one common phase, and n knocks turn it by i to the n
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 14:01 Pacific: "Yes, look for prior work on this. I
 think we've already got our field"; 14:05: "Proceed", to this seat's question whether the raw form is left
 unchanged by the occupant's own step, from the typed E4 and record 145 rows. Record 145 (a hold is the occupant's
 moments of re-entry superposed) and row 558 (its drawings, carry and number); row 559, statement 2 (a hold is left
 as it is by its step). Record 122, part 2: the occupant's own step of re-entry is the knock on a place's two
 outputs (row 454). The ruling of 10 December 21:24: the carrier is the raw form of the occupant; records are its
 phase-blind shadow (record 153). The author's question of 7 December 20:09: "The missing fixed frame is the raw
 form of the occupant. Because it is in superposition it is fixed?"
status: RESEARCH. A theorem on row 558's definitions; no definition is added.
statement: 1. A carried drawing's number is the sum of each mark's multiplicity times the number of where the step
 takes it. 2. The knock turns the number of each way by i. 3. The occupant's own step turns every drawing's number
 by exactly i. 4. n knocks turn it by i to the n; four knocks leave it as it is.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_UnderRecord145AHoldIsTheKnocksMomentsSuperposedOnAPlacesTwoOutputsTheClocksTwoMomentsTheirCarryAndNumber
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace APFBuilder.RawFormFixedFrame

open APFPaper5.K2.Record145 APFPaper5.K2.RunOfKnocks APFOriented

/-- **1. A carried drawing's number** is each mark's multiplicity times the number of where the step takes it. -/
theorem the_number_of_a_carried_drawing (f : Bool × Bool → Bool × Bool) (c : Drawing (Bool × Bool)) :
    numOf (carry f c) =
      ∑ x, (c x : GaussianInt) * ⟨APFMark.Inside.signZ (f x).1, APFMark.Inside.signZ (f x).2⟩ := by
  unfold numOf carry
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **2. The knock turns the number of each way by i.** -/
theorem the_knock_turns_each_ways_number_by_i (x : Bool × Bool) :
    (⟨APFMark.Inside.signZ (knock x).1, APFMark.Inside.signZ (knock x).2⟩ : GaussianInt) =
      ⟨0, 1⟩ * ⟨APFMark.Inside.signZ x.1, APFMark.Inside.signZ x.2⟩ := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> (ext <;> simp [knock, APFMark.Inside.signZ])

/-- **3. The occupant's own step turns every drawing's number by exactly i.** -/
theorem the_occupants_step_turns_every_raw_forms_number_by_i (c : Drawing (Bool × Bool)) :
    numOf (carry knock c) = ⟨0, 1⟩ * numOf c := by
  rw [the_number_of_a_carried_drawing]
  unfold numOf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [the_knock_turns_each_ways_number_by_i]
  ring

/-- **4. n knocks turn every drawing's number by i to the n; four knocks leave it as it is.** -/
theorem n_knocks_turn_every_raw_forms_number_by_i_to_the_n (n : ℕ) (c : Drawing (Bool × Bool)) :
    numOf (carry (knock^[n]) c) = (⟨0, 1⟩ : GaussianInt) ^ n * numOf c := by
  have h : ∀ x : Bool × Bool,
      (⟨APFMark.Inside.signZ ((knock^[n]) x).1, APFMark.Inside.signZ ((knock^[n]) x).2⟩ : GaussianInt) =
        (⟨0, 1⟩ : GaussianInt) ^ n * ⟨APFMark.Inside.signZ x.1, APFMark.Inside.signZ x.2⟩ := by
    intro x
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', the_knock_turns_each_ways_number_by_i, ih, pow_succ]
      ring
  rw [the_number_of_a_carried_drawing]
  unfold numOf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h]
  ring

theorem four_knocks_leave_every_raw_forms_number_as_it_is (c : Drawing (Bool × Bool)) :
    numOf (carry (knock^[4]) c) = numOf c := by
  rw [n_knocks_turn_every_raw_forms_number_by_i_to_the_n]
  have : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by decide
  rw [this, one_mul]

end APFBuilder.RawFormFixedFrame
