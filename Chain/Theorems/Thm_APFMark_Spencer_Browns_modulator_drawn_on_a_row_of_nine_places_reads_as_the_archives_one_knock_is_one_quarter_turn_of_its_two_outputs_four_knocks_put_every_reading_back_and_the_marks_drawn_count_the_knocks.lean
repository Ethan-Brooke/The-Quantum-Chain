/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_Spencer_Browns_modulator_drawn_on_a_row_of_nine_places_reads_as_the_archives_one_knock_is_one_quarter_turn_of_its_two_outputs_four_knocks_put_every_reading_back_and_the_marks_drawn_count_the_knocks
title: Spencer-Brown's modulator drawn on a row of nine places of the world of several places: the drawn ring step reads as the archive's ring step, a drawn knock reads as a knock; on a row whose ring is settled one knock is one quarter turn of the two outputs, two knocks turn both outputs over and leave the side, four knocks put every reading back and no fewer do; no bill fixed by what the row reads charges every knock; the marks drawn at the side count the knocks; and a knock is not a process that works place by place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"). A direction. No ruling.
 CONSULTED FIRST. Def_LawsOfForm_Modulator (the archive's). Thm_APFPaper5_K1_the_two_ends_of_a_mark_
 make_the_wave_and_the_modulator_turns_a_quarter_... (pass 187) for one input given to a settled
 modulator. Thm_APFPaper5_K1_moves_iff_quarter_turn for what the quarter turn of a pair does.
 Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_... (pass 189) for the side and
 the ring: there and back turns both outputs over. Thm_APFMark_a_standing_mark_holds_a_side_... (pass
 193) for four knocks and for a bill fixed by the state. Thm_APFMark_the_world_of_several_places_
 meets_the_declared_forms_... (pass 197) for: two states have the same profile exactly when they agree
 in value at every place.
status: every theorem is said of SUPPLIED data and of TYPING CHOICES of this seat that are not ruled (see
 the definition file). The results of passes 186 to 189 and 193 on two values and eight are CARRIED to
 rows of arrangements by one fact, proved here: a drawn knock reads as a knock. A knock redraws a place
 from other places and is proved here to be no process that works place by place; the declared forms
 were checked of protocols only, and the places of the world of pass 197 are supplied as kept apart.
 So the modulator is on the world's states and is not one of the world's processes. Nothing here
 follows from the declared forms.
statement: PART 1. The ring step as drawn reads as the archive's ring step; settling likewise; a knock
 as drawn reads as a knock; so do any number of knocks; every side and ring is what some row reads.
 PART 2. On a row whose ring is settled: one knock turns the side over, leaves the ring settled and is
 one quarter turn of the two outputs; two knocks leave the side as it reads and turn both outputs over;
 four knocks put every reading back and the row is again the same physical state; after one, two or
 three knocks the row does not read as it did; no bill fixed by what the row reads charges every knock.
 PART 3. Each knock draws one more mark at the side; after a number of knocks the marks drawn at the
 side are that many more; the row itself never comes back. PART 4. A knock as drawn is not a process
 that works place by place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces
import Definitions.Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces
import Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over
import Theorems.Thm_APFMark_a_standing_mark_holds_a_side_against_every_run_of_steps_inside_it_a_step_acts_on_the_two_values_in_one_of_four_ways_and_a_bill_fixed_by_the_state_cannot_charge_every_step_of_a_run_that_returns
import Theorems.Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_costs_add_and_A2_keeps_exactly_what_the_occupant_carries
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-! ## Part 1. What is drawn reads as the archive's modulator -/

/-- The ring step as drawn reads as the archive's ring step. -/
theorem the_ring_step_as_drawn_reads_as_the_archives_ring_step (a : Form) (s : Fin 8 → Form) :
    (fun i => value (ringStepDrawn a s i)) = eightStep (value a) (fun i => value (s i)) := by
  funext i
  fin_cases i <;> rfl

/-- Settling as drawn reads as the archive's settling. -/
theorem settling_as_drawn_reads_as_the_archives_settling (a : Form) (k : Nat)
    (s : Fin 8 → Form) :
    (fun i => value (settleDrawn a k s i)) = settle eightStep (value a) k (fun i => value (s i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (fun i => value (ringStepDrawn a (settleDrawn a k s) i)) =
      eightStep (value a) (settle eightStep (value a) k (fun i => value (s i)))
    rw [the_ring_step_as_drawn_reads_as_the_archives_ring_step, ih]

/-- A knock as drawn reads as a knock. -/
theorem a_knock_as_drawn_reads_as_a_knock (x : Row 8) :
    sideAndRingOf (knockDrawn x) = APFPaper5.K1.SideAndRing.knock (sideAndRingOf x) := by
  have e : (fun j : Fin 8 => value (knockDrawn x j.succ)) =
      fun j => value (settleDrawn (Form.cross (x 0)) 4 (fun j => x j.succ) j) := by
    funext j
    show value (Fin.cases (motive := fun _ => Form) (Form.cross (x 0))
      (settleDrawn (Form.cross (x 0)) 4 (fun j => x j.succ)) j.succ) = _
    rw [Fin.cases_succ]
  show (value (knockDrawn x 0), fun j : Fin 8 => value (knockDrawn x j.succ)) =
    (!(value (x 0)), settle eightStep (!(value (x 0))) 4 (fun j : Fin 8 => value (x j.succ)))
  rw [e, settling_as_drawn_reads_as_the_archives_settling]
  rfl

/-- Any number of knocks as drawn read as that many knocks. -/
theorem knocks_as_drawn_read_as_knocks (n : Nat) (x : Row 8) :
    sideAndRingOf (knockDrawn^[n] x) = APFPaper5.K1.SideAndRing.knock^[n] (sideAndRingOf x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      a_knock_as_drawn_reads_as_a_knock, ih]

/-- Every side and ring is what some row reads. -/
theorem every_side_and_ring_is_what_some_row_reads (z : APFPaper5.K1.SideAndRing.St) :
    sideAndRingOf (rowReading z) = z := by
  obtain ⟨b, r⟩ := z
  have e1 : value (rowReading (b, r) 0) = b := by
    show value (if b then marked else Form.blank) = b
    cases b <;> rfl
  have e2 : (fun j : Fin 8 => value (rowReading (b, r) j.succ)) = r := by
    funext j
    show value (Fin.cases (motive := fun _ => Form) (if b then marked else Form.blank)
      (fun j => if r j then marked else Form.blank) j.succ) = _
    rw [Fin.cases_succ]
    show value (if r j then marked else Form.blank) = r j
    cases r j <;> rfl
  show (value (rowReading (b, r) 0), fun j : Fin 8 => value (rowReading (b, r) j.succ)) = (b, r)
  rw [e1, e2]

/-! ## Part 2. The quarter turn, on a row whose ring is settled -/

/-- On a row whose ring is settled, one knock turns the side over, leaves the ring settled, and is one
quarter turn of the two outputs: the first output becomes the second turned over and the second
becomes the first. -/
theorem on_a_row_whose_ring_is_settled_one_knock_is_one_quarter_turn_of_the_two_outputs
    (x : Row 8) (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x)) :
    APFPaper5.K1.SideAndRing.held (sideAndRingOf (knockDrawn x)) ∧
      value (knockDrawn x 0) = !(value (x 0)) ∧
      value (knockDrawn x (Fin.succ 3)) =
        APFPaper5.K1.quarterOn (3 : Fin 8) 7 (fun j => value (x j.succ)) 3 ∧
      value (knockDrawn x (Fin.succ 7)) =
        APFPaper5.K1.quarterOn (3 : Fin 8) 7 (fun j => value (x j.succ)) 7 ∧
      value (knockDrawn x (Fin.succ 3)) = !(value (x (Fin.succ 7))) ∧
      value (knockDrawn x (Fin.succ 7)) = value (x (Fin.succ 3)) := by
  have hk := a_knock_as_drawn_reads_as_a_knock x
  have hne : (!(value (x 0))) ≠ value (x 0) := by
    cases value (x 0) <;> decide
  obtain ⟨h1, _, h3⟩ := APFPaper5.K1.one_input_given_to_a_settled_modulator 4 (Nat.le_refl 4)
    (value (x 0)) (!(value (x 0))) (fun j => value (x j.succ)) hz
  obtain ⟨q3, q7⟩ := h3 hne
  obtain ⟨a3, a7, _⟩ := APFPaper5.K1.quarterOn_apply (3 : Fin 8) 7 (by decide)
    (fun j => value (x j.succ))
  have k3 : value (knockDrawn x (Fin.succ 3)) =
      APFPaper5.K1.quarterOn (3 : Fin 8) 7 (fun j => value (x j.succ)) 3 :=
    (congrFun (congrArg Prod.snd hk) 3).trans q3
  have k7 : value (knockDrawn x (Fin.succ 7)) =
      APFPaper5.K1.quarterOn (3 : Fin 8) 7 (fun j => value (x j.succ)) 7 :=
    (congrFun (congrArg Prod.snd hk) 7).trans q7
  refine ⟨?_, rfl, k3, k7, k3.trans a3, k7.trans a7⟩
  rw [hk]
  exact h1

/-- On a row whose ring is settled, two knocks leave the side as it reads and turn both outputs over,
and the row does not read as it did. -/
theorem on_a_row_whose_ring_is_settled_two_knocks_leave_the_side_and_turn_both_outputs_over
    (x : Row 8) (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x)) :
    value (knockDrawn (knockDrawn x) 0) = value (x 0) ∧
      value (knockDrawn (knockDrawn x) (Fin.succ 3)) = !(value (x (Fin.succ 3))) ∧
      value (knockDrawn (knockDrawn x) (Fin.succ 7)) = !(value (x (Fin.succ 7))) ∧
      sideAndRingOf (knockDrawn (knockDrawn x)) ≠ sideAndRingOf x := by
  have e : sideAndRingOf (knockDrawn (knockDrawn x)) =
      APFPaper5.K1.SideAndRing.thereAndBack (sideAndRingOf x) := by
    rw [a_knock_as_drawn_reads_as_a_knock, a_knock_as_drawn_reads_as_a_knock,
      APFPaper5.K1.with_the_ring_in_the_state_the_keepers_answer_is_a_second_knock]
  obtain ⟨_, _, b0, b3, b7, bne, _⟩ :=
    APFPaper5.K1.with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over
      (sideAndRingOf x) hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst e).trans b0
  · exact (congrFun (congrArg Prod.snd e) 3).trans b3
  · exact (congrFun (congrArg Prod.snd e) 7).trans b7
  · rw [e]
    exact bne

/-- On a row whose ring is settled, four knocks put what the row reads back. -/
theorem on_a_row_whose_ring_is_settled_four_knocks_put_what_it_reads_back (x : Row 8)
    (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x)) :
    sideAndRingOf (knockDrawn^[4] x) = sideAndRingOf x := by
  rw [knocks_as_drawn_read_as_knocks]
  exact APFPaper5.K1.with_the_ring_in_the_state_four_knocks_put_everything_back _ hz

/-- So after four knocks every place reads as it did, and the row is again the same physical state. -/
theorem on_a_row_whose_ring_is_settled_after_four_knocks_every_place_reads_as_it_did
    (x : Row 8) (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x)) :
    (∀ i, value (knockDrawn^[4] x i) = value (x i)) ∧
      follows 8 (knockDrawn^[4] x) = follows 8 x := by
  have e := on_a_row_whose_ring_is_settled_four_knocks_put_what_it_reads_back x hz
  have hv : ∀ i, value (knockDrawn^[4] x i) = value (x i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact congrArg Prod.fst e
    · intro j
      exact congrFun (congrArg Prod.snd e) j
  exact ⟨hv, (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place 8
    _ _).mpr hv⟩

/-- After one, two or three knocks a row whose ring is settled does not read as it did: the readings
come round in four knocks and no fewer. -/
theorem on_a_row_whose_ring_is_settled_the_readings_do_not_come_back_before_four_knocks
    (x : Row 8) (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x)) :
    ∀ n, 0 < n → n < 4 → sideAndRingOf (knockDrawn^[n] x) ≠ sideAndRingOf x := by
  have h1 : sideAndRingOf (knockDrawn x) ≠ sideAndRingOf x := by
    intro e
    have e0 : (!(value (x 0))) = value (x 0) := congrArg Prod.fst e
    revert e0
    cases value (x 0) <;> decide
  have h2 := (on_a_row_whose_ring_is_settled_two_knocks_leave_the_side_and_turn_both_outputs_over
    x hz).2.2.2
  have h4 := on_a_row_whose_ring_is_settled_four_knocks_put_what_it_reads_back x hz
  intro n hn0 hn4
  match n, hn0, hn4 with
  | 1, _, _ => exact h1
  | 2, _, _ => exact h2
  | 3, _, _ =>
    intro e3
    apply h1
    have e4 : sideAndRingOf (knockDrawn^[4] x) = sideAndRingOf (knockDrawn x) := by
      have s1 : knockDrawn^[4] x = knockDrawn (knockDrawn^[3] x) :=
        Function.iterate_succ_apply' knockDrawn 3 x
      rw [s1, a_knock_as_drawn_reads_as_a_knock, e3, ← a_knock_as_drawn_reads_as_a_knock]
    exact e4.symm.trans h4

/-- No bill fixed by what the row reads charges every knock. -/
theorem on_a_row_whose_ring_is_settled_no_bill_fixed_by_what_it_reads_charges_every_knock
    (x : Row 8) (hz : APFPaper5.K1.SideAndRing.held (sideAndRingOf x))
    (bill : APFPaper5.K1.SideAndRing.St → Int) :
    ¬ ∀ i, i < 4 → bill (sideAndRingOf (knockDrawn^[i] x)) + 1 ≤
      bill (sideAndRingOf (knockDrawn^[i + 1] x)) := by
  intro h
  refine APFPaper5.K1.with_the_ring_in_the_state_no_bill_fixed_by_the_state_charges_every_knock
    bill (sideAndRingOf x) hz ?_
  intro i hi
  have hi' := h i hi
  rw [knocks_as_drawn_read_as_knocks, knocks_as_drawn_read_as_knocks] at hi'
  exact hi'

/-! ## Part 3. The marks drawn count the knocks -/

/-- Each knock draws one more mark at the side. -/
theorem each_knock_as_drawn_draws_one_more_mark_at_the_side (x : Row 8) :
    APFMark.marksDrawn (knockDrawn x 0) = APFMark.marksDrawn (x 0) + 1 := rfl

/-- After a number of knocks the marks drawn at the side are that many more. -/
theorem the_marks_drawn_at_the_side_count_the_knocks (n : Nat) (x : Row 8) :
    APFMark.marksDrawn (knockDrawn^[n] x 0) = APFMark.marksDrawn (x 0) + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', each_knock_as_drawn_draws_one_more_mark_at_the_side, ih]
    rfl

/-- So the row itself never comes back, though what it reads does. -/
theorem the_row_itself_never_comes_back (n : Nat) (hn : 0 < n) (x : Row 8) :
    knockDrawn^[n] x ≠ x := by
  intro e
  have h := the_marks_drawn_at_the_side_count_the_knocks n x
  rw [e] at h
  omega

/-! ## Part 4. A knock is not one of the world's processes -/

/-- A knock as drawn is not a process that works place by place: what it leaves at the first place of
the ring depends on what is at the side. -/
theorem a_knock_as_drawn_is_not_a_process_that_works_place_by_place :
    ¬ ∃ c : Proc 8, ∀ x : Row 8, runProc 8 c x = knockDrawn x := by
  rintro ⟨c, hc⟩
  have k1 : ∀ x : Row 8, knockDrawn x (Fin.succ 0) =
      Form.cross (Form.beside (Form.cross (x 0))
        (settleDrawn (Form.cross (x 0)) 3 (fun j => x j.succ) 7)) := fun _ => rfl
  have h1 := congrFun (hc (fun _ => Form.blank)) (Fin.succ 0)
  have h2 := congrFun (hc (fun j => if j = 0 then marked else Form.blank)) (Fin.succ 0)
  have e : runProc 8 c (fun _ => Form.blank) (Fin.succ 0) =
      runProc 8 c (fun j => if j = 0 then marked else Form.blank) (Fin.succ 0) := rfl
  rw [h1, h2, k1, k1] at e
  have e2 := (Form.beside.inj (Form.cross.inj e)).1
  have e3 : Form.blank = marked := Form.cross.inj e2
  exact absurd (congrArg value e3) (by decide)

end APFMark.Places
