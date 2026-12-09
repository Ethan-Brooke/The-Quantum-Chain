/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family
title: A context of two modulators at every point turns with the grid point by point, is alike everywhere, and
 holds only one way on each heading; so a sum of ways needs a family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:15 Pacific: "Proceed", to step 1: the one
 world with a context of marks at every point (record 107). A direction; not a ruling. Rulings used, by the
 records on file: record 107 (a place is the family of contexts at a point; neighbours at neighbouring points);
 21 November 10:31 HST, A (the rule is the same at every place, where nothing is held) and B (in one record a
 way reaches only a neighbouring place); 20 November 13:10 HST, numbers add where ways meet. This seat's
 theorem of 26 November that, with the rings settled, a knock of both modulators is the turn in place by the
 unit. Sib's theorem of 1 December that two modulators read as the number of the tally of one way on each
 heading. Imported: row 371 (pass 372), whose whole points of three axes are the points here.
status: PROVED, of the SUPPLIED field of marks (Def_APFOne_AFieldOfMarksAContextOfTwoModulatorsAtEveryPointOfTheGridAndWhatItReadsThere). The rings settled enter as a hypothesis where used.
statement: in words.
 1. (the_points_of_the_field_are_the_whole_points_of_three_axes) A point of the field is a whole point of three
    axes, one to one: the points of row 371.
 2. (with_every_ring_settled_a_knock_at_every_point_reads_as_the_turn_in_place_at_every_point) A knock at every
    point reads, at each point, as the grid's turn in place by the unit.
 3. (with_every_ring_settled_a_knock_at_one_point_turns_the_number_there_and_no_other) A knock at one point
    turns the number there and leaves every other point's: one place at a time, as B has it.
 4. (the_field_of_marks_is_the_same_at_every_point) Moving the field moves what it reads, goes with the knock
    at every point, and keeps the rings settled: the field is alike everywhere, as A has it.
 5. (with_every_ring_settled_a_field_in_step_stays_in_step_when_the_grid_turns_and_every_point_is_knocked)
    A field of the grid's numbers in step with the field of marks stays in step when the grid turns and every
    point is knocked: the one world's tie, at every point.
 6. (every_part_a_context_of_two_modulators_reads_is_one_or_minus_one) Every part one context of two modulators
    reads is one or minus one: one way on each heading, no more and no fewer.
 7. (so_a_field_whose_first_part_somewhere_is_no_sign_is_in_step_with_no_field_of_marks) So a field of the
    grid's numbers whose first part at some point is not one or minus one is in step with no field of marks.
 8. (so_a_way_held_with_its_reverse_and_two_like_ways_on_each_heading_are_in_step_with_no_field_of_marks)
    In particular a way held with its reverse, number nought, and two like ways on each heading, number two
    in each part, are each in step with no field of marks.
note: What it shows. With one context of two modulators at a point, the marks turn with the grid point by
 point, are alike everywhere, and act one place at a time. But one context holds one way on each heading.
 Where ways meet their numbers add (20 November 13:10), and a sum of ways, or a way with its reverse, is
 beyond one context. That is what record 107's family at a point is for, and where piece 1a's tally sits. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFieldOfMarksAContextOfTwoModulatorsAtEveryPointOfTheGridAndWhatItReadsThere
import Theorems.Thm_APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other
import Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods

set_option autoImplicit false

namespace APFOne.FieldOfMarks

open APFMark.Inside (St modulator knockIn cellIn readsCell numOfTwo signZ)
open APFPaper6.TurnRule3 (V3 Num4)

/-- **1. A point of the field is a whole point of three axes, one to one.** -/
theorem the_points_of_the_field_are_the_whole_points_of_three_axes : Nonempty (V3 ≃ (Fin 3 → ℤ)) :=
  ⟨{ toFun := fun p => ![p.x, p.y, p.z]
     invFun := fun v => ⟨v 0, v 1, v 2⟩
     left_inv := fun _ => rfl
     right_inv := fun v => by funext i; fin_cases i <;> rfl }⟩

/-- **2. A knock at every point reads, at each point, as the turn in place by the unit.** -/
theorem with_every_ring_settled_a_knock_at_every_point_reads_as_the_turn_in_place_at_every_point
    (m : MarkField) (hm : Settled m) (p : V3) :
    readAt (knockAll m) p = APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (readAt m p) :=
  APFMark.Wired.with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit
    (m p).1 (m p).2 (hm p).1 (hm p).2

/-- **3. A knock at one point turns the number there and leaves every other point's.** -/
theorem with_every_ring_settled_a_knock_at_one_point_turns_the_number_there_and_no_other
    (m : MarkField) (hm : Settled m) (q : V3) :
    readAt (knockAt q m) q = APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (readAt m q) ∧
      ∀ p, p ≠ q → readAt (knockAt q m) p = readAt m p := by
  refine ⟨?_, fun p hp => ?_⟩
  · unfold readAt knockAt
    rw [if_pos rfl]
    exact APFMark.Wired.with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit
      (m q).1 (m q).2 (hm q).1 (hm q).2
  · unfold readAt knockAt
    rw [if_neg hp]

/-- **4. The field of marks is the same at every point.** -/
theorem the_field_of_marks_is_the_same_at_every_point (m : MarkField) (a p : V3) :
    readAt (shiftBy a m) p = readAt m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩ ∧
      knockAll (shiftBy a m) = shiftBy a (knockAll m) ∧ (Settled m → Settled (shiftBy a m)) :=
  ⟨rfl, rfl, fun hm _ => hm _⟩

/-- **5. A field in step stays in step when the grid turns and every point is knocked.** -/
theorem with_every_ring_settled_a_field_in_step_stays_in_step_when_the_grid_turns_and_every_point_is_knocked
    (F : V3 → Num4) (m : MarkField) (hm : Settled m) (hF : InStep F m) :
    InStep (fun p => APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ (F p)) (knockAll m) := by
  intro p
  simp only [hF p]
  exact (with_every_ring_settled_a_knock_at_every_point_reads_as_the_turn_in_place_at_every_point m hm p).symm

/-- **6. Every part one context of two modulators reads is one or minus one.** -/
theorem every_part_a_context_of_two_modulators_reads_is_one_or_minus_one (m : MarkField) (p : V3) :
    ((readAt m p).r = 1 ∨ (readAt m p).r = -1) ∧ ((readAt m p).x = 1 ∨ (readAt m p).x = -1) ∧
      ((readAt m p).y = 1 ∨ (readAt m p).y = -1) ∧ ((readAt m p).z = 1 ∨ (readAt m p).z = -1) := by
  have hs : ∀ b : Bool, signZ b = 1 ∨ signZ b = -1 := by
    intro b
    cases b <;> simp [signZ]
  unfold readAt numOfTwo
  exact ⟨hs _, hs _, hs _, hs _⟩

/-- **7. So a field whose first part somewhere is no sign is in step with no field of marks.** -/
theorem so_a_field_whose_first_part_somewhere_is_no_sign_is_in_step_with_no_field_of_marks
    (F : V3 → Num4) (p : V3) (h : (F p).r ≠ 1 ∧ (F p).r ≠ -1) : ¬ ∃ m, InStep F m := by
  rintro ⟨m, hm⟩
  have e := (every_part_a_context_of_two_modulators_reads_is_one_or_minus_one m p).1
  rw [← hm p] at e
  rcases e with e | e
  exacts [h.1 e, h.2 e]

/-- **8. A way held with its reverse, and two like ways on each heading, are in step with no field of marks.** -/
theorem so_a_way_held_with_its_reverse_and_two_like_ways_on_each_heading_are_in_step_with_no_field_of_marks :
    (¬ ∃ m, InStep (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) m) ∧ (¬ ∃ m, InStep (fun _ => (⟨2, 2, 2, 2⟩ : Num4)) m) :=
  ⟨so_a_field_whose_first_part_somewhere_is_no_sign_is_in_step_with_no_field_of_marks _ ⟨0, 0, 0⟩
      ⟨by decide, by decide⟩,
    so_a_field_whose_first_part_somewhere_is_no_sign_is_in_step_with_no_field_of_marks _ ⟨0, 0, 0⟩
      ⟨by decide, by decide⟩⟩

end APFOne.FieldOfMarks
