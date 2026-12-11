/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFMark_a_standing_mark_holds_a_side_against_every_run_of_steps_inside_it_a_step_acts_on_the_two_values_in_one_of_four_ways_and_a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
title: Three facts for reading the open items against the papers: a step acts on the two values in one of four ways, and one that holds a side has no way back; a standing mark holds a side against every run of steps taken inside it; and a bill fixed by the state cannot charge every step of a run that returns
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 20:40 Pacific time ("Answers to open items mentioned here
 can be derived from the framework and known element of physics - Do so now."). Paper 3 Technical
 Supplement v1.15 (the cost-kind theorem: no standing rent; the energy of a state is a path-independent
 state function) and Paper 1 Technical Supplement v9.28 (the definition of a physical distinction; the
 four regimes for the floor), read on Google Drive today. The theorem files of passes 189, 191 and 192.
 FOUNDATION_INPUTS is not consumed: no declared form is used.
consumes_inputs: none.
named_hypotheses: none. Parts 1 and 2 are of the arithmetic of marks. Part 3 is general, and then of the
 supplied world SideAndRing of pass 189.
statement: Part 1. (a_hole_acts_on_the_two_values_in_one_of_four_ways) it leaves the value, turns it
 over, sends both to marked, or sends both to unmarked.
 (a_step_that_holds_a_side_whatever_it_is_given_has_no_way_back) it sends the two simple expressions,
 whose values differ, to one value, and taken twice it does what it does once.
 Part 2. (one_standing_mark_holds_the_marked_side_against_every_run_of_steps_taken_inside_it)
 (two_standing_marks_hold_the_unmarked_side_against_every_run_of_steps_taken_inside_them).
 Part 3. (a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns)
 (with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock)
 (with_the_ring_in_the_state_four_knocks_put_everything_back)
 (with_the_ring_in_the_state_no_bill_fixed_by_the_state_charges_every_knock).
reading: these are the typed parts of answers that rest on the papers' own sentences. Holding is one
 standing commitment whatever is done inside it. A step that holds a side whatever it is given is of
 the kind that discards. And where the bill is fixed by the state and the state comes back, the turning
 is not booked.
not_claimed: that the papers' sentences are declared forms of the inputs; that a standing mark is what
 the inputs call an enforcement protocol; that a bill fixed by the state is what B06 says; that the
 world SideAndRing is a world of the inputs; that any input is derived from the mark; that the wave is
 derived from the declared forms; time as a primitive.
-/
import Theorems.Thm_APFMark_the_wave_in_marks_meets_the_ruled_reading_with_two_crossings_as_the_change_the_perturbation_cannot_see_and_what_two_ways_of_counting_give

set_option autoImplicit false
namespace APFMark
open LawsOfForm

/-! ## Part 1. The four ways a step acts on the two values -/

theorem a_hole_acts_on_the_two_values_in_one_of_four_ways (c : Hole) :
    (∀ a, value (fill c a) = value a) ∨ (∀ a, value (fill c a) = !(value a)) ∨
      (∀ a, value (fill c a) = true) ∨ (∀ a, value (fill c a) = false) := by
  induction c with
  | here => exact Or.inl (fun _ => rfl)
  | under c ih =>
    rcases ih with h | h | h | h
    · exact Or.inr (Or.inl (fun a => by
        show (!(value (fill c a))) = !(value a)
        rw [h a]))
    · exact Or.inl (fun a => by
        show (!(value (fill c a))) = value a
        rw [h a, Bool.not_not])
    · exact Or.inr (Or.inr (Or.inr (fun a => by
        show (!(value (fill c a))) = false
        rw [h a]
        rfl)))
    · exact Or.inr (Or.inr (Or.inl (fun a => by
        show (!(value (fill c a))) = true
        rw [h a]
        rfl)))
  | before c b ih =>
    cases hb : value b
    · rcases ih with h | h | h | h
      · exact Or.inl (fun a => by
          show (value (fill c a) || value b) = value a
          rw [h a, hb, Bool.or_false])
      · exact Or.inr (Or.inl (fun a => by
          show (value (fill c a) || value b) = !(value a)
          rw [h a, hb, Bool.or_false]))
      · exact Or.inr (Or.inr (Or.inl (fun a => by
          show (value (fill c a) || value b) = true
          rw [h a, hb]
          rfl)))
      · exact Or.inr (Or.inr (Or.inr (fun a => by
          show (value (fill c a) || value b) = false
          rw [h a, hb]
          rfl)))
    · exact Or.inr (Or.inr (Or.inl (fun a => by
        show (value (fill c a) || value b) = true
        rw [hb, Bool.or_true])))
  | after b c ih =>
    cases hb : value b
    · rcases ih with h | h | h | h
      · exact Or.inl (fun a => by
          show (value b || value (fill c a)) = value a
          rw [h a, hb, Bool.false_or])
      · exact Or.inr (Or.inl (fun a => by
          show (value b || value (fill c a)) = !(value a)
          rw [h a, hb, Bool.false_or]))
      · exact Or.inr (Or.inr (Or.inl (fun a => by
          show (value b || value (fill c a)) = true
          rw [h a, hb]
          rfl)))
      · exact Or.inr (Or.inr (Or.inr (fun a => by
          show (value b || value (fill c a)) = false
          rw [h a, hb]
          rfl)))
    · exact Or.inr (Or.inr (Or.inl (fun a => by
        show (value b || value (fill c a)) = true
        rw [hb, Bool.true_or])))

theorem a_step_that_holds_a_side_whatever_it_is_given_has_no_way_back (c : Hole) (v : Bool)
    (h : ∀ a, value (fill c a) = v) :
    value (fill c Form.blank) = value (fill c marked) ∧ value Form.blank ≠ value marked ∧
      ∀ a, value (fill c (fill c a)) = value (fill c a) := by
  refine ⟨by rw [h, h], by decide, fun a => by rw [h, h]⟩

/-! ## Part 2. A standing mark holds a side whatever is done inside it -/

theorem one_standing_mark_holds_the_marked_side_against_every_run_of_steps_taken_inside_it
    (a : Form) (steps : List Hole) :
    value (fill (Hole.after marked Hole.here) (runOf a steps)) = true ∧
      holeMarks (Hole.after marked Hole.here) = 1 := by
  refine ⟨?_, rfl⟩
  show (value marked || value (runOf a steps)) = true
  have e : value marked = true := rfl
  rw [e, Bool.true_or]

theorem two_standing_marks_hold_the_unmarked_side_against_every_run_of_steps_taken_inside_them
    (a : Form) (steps : List Hole) :
    value (fill (Hole.under (Hole.before Hole.here marked)) (runOf a steps)) = false ∧
      holeMarks (Hole.under (Hole.before Hole.here marked)) = 2 :=
  ⟨the_hole_that_erases_has_two_marks.1 _, rfl⟩

/-! ## Part 3. A bill fixed by the state, on a run that returns -/

theorem a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
    {X : Type*} (bill : X → Int) (x : Nat → X) (n : Nat)
    (hcharge : ∀ i, i < n → bill (x i) + 1 ≤ bill (x (i + 1))) (hback : x n = x 0) : n = 0 := by
  have key : ∀ m, m ≤ n → bill (x 0) + (m : Int) ≤ bill (x m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hcharge m (by omega)
      omega
  have h := key n (Nat.le_refl n)
  rw [hback] at h
  omega

end APFMark

namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

theorem with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock (z : SideAndRing.St) :
    SideAndRing.thereAndBack z = SideAndRing.knock (SideAndRing.knock z) := by
  obtain ⟨b, s⟩ := z
  cases b <;> rfl

theorem with_the_ring_in_the_state_four_knocks_put_everything_back (z : SideAndRing.St)
    (hz : SideAndRing.held z) : SideAndRing.knock^[4] z = z := by
  have e : SideAndRing.knock^[4] z = SideAndRing.thereAndBack (SideAndRing.thereAndBack z) := by
    rw [with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock,
      with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock]
    rfl
  rw [e]
  exact (with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over z
    hz).2.2.2.2.2.2

theorem with_the_ring_in_the_state_no_bill_fixed_by_the_state_charges_every_knock
    (bill : SideAndRing.St → Int) (z : SideAndRing.St) (hz : SideAndRing.held z) :
    ¬ ∀ i, i < 4 →
      bill (SideAndRing.knock^[i] z) + 1 ≤ bill (SideAndRing.knock^[i + 1] z) := by
  intro h
  have h4 := APFMark.a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns bill
    (fun i => SideAndRing.knock^[i] z) 4 h
    (with_the_ring_in_the_state_four_knocks_put_everything_back z hz)
  omega

end APFPaper5.K1
