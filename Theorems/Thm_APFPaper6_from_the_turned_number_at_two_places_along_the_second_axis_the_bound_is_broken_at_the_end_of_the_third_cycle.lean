/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_from_the_turned_number_at_two_places_along_the_second_axis_the_bound_is_broken_at_the_end_of_the_third_cycle
title: The records of the model pass sums and moves through; so from the turned number at two places two hops apart along the second axis, after eighteen records the number at the place two back, four back and two on is (4096, -12288, 8192, -24576), and the bound of pass 140 is broken there at the end of the third cycle of the rule on file
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 19:29 HST: "Yes", to this seat's question "Shall I run that test, to
 see whether the mark then follows the travel closely and the caps go away?" A direction; no ruling.
 Def_APFPaper6_AStartAtTwoPlaces (this pass), SUPPLIED. The theorem files of passes 138, 139 and
 140. The machine runs of this pass, which found the place.
consumes_inputs: none.
statement: (a_record_of_two_patterns_added) a record of the model of two numbers at every place
 added is the two records added. (a_record_of_a_pattern_moved) a record of a number at every place
 moved by a step is the record moved by that step. (the_records_of_two_patterns_added,
 the_records_of_a_pattern_moved) the same for the records of any list of axes.
 (the_start_at_two_places_is_the_turned_number_at_each_and_nothing_elsewhere) the start has the
 number with parts 1, 0, 1, 0 at (0, 0, 0) and at (0, 2, 0) and nothing at any other place.
 (after_eighteen_records_from_two_places_the_number_at_one_place) after the eighteen records of
 three cycles from that start, the number at the place (-2, -4, 2) has parts 4096, -12288, 8192,
 -24576. (the_spare_of_that_number_is_below_nothing) its sparePlus is below nothing.
 (at_the_end_of_the_third_cycle_on_file_from_two_places_the_spare_is_below_nothing) so sixty-four
 times the pattern of the rule on file at that place, after three cycles from that start laid on the
 first axis, is a number laid on the first axis whose sparePlus is below nothing.
reading: the bound of pass 140 is a thing about a start at one place. A start spread along the
 second axis breaks it at the end of a cycle.
not_claimed: anything for a start spread along the first or the third axis; by machine those keep
 the bound to thirty-six records. That a start at two places is one thing. That the mark follows the
 direction of travel for long waves: by machine, in floating point. A chance. Born. Nothing here is
 derived from the inputs.
-/
import Definitions.Def_APFPaper6_AStartAtTwoPlaces
import Theorems.Thm_APFPaper6_at_the_end_of_each_of_the_first_three_cycles_a_bound_on_the_cross_numbers_holds_at_every_place_and_inside_a_cycle_it_is_broken

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_record_of_two_patterns_added (a : ℕ) (Q1 Q2 : V3 → Num4) :
    recordF a (addedTo Q1 Q2) = addedTo (recordF a Q1) (recordF a Q2) := by
  funext x
  ext <;> simp only [recordF, addedTo, numPlus, numMinus, sideOf, qmul] <;> ring

theorem a_record_of_a_pattern_moved (a : ℕ) (v : V3) (Q : V3 → Num4) :
    recordF a (movedBy v Q) = movedBy v (recordF a Q) := by
  funext x
  have hb : (⟨(hopBack a x).x - v.x, (hopBack a x).y - v.y, (hopBack a x).z - v.z⟩ : V3) =
      hopBack a ⟨x.x - v.x, x.y - v.y, x.z - v.z⟩ := by
    rcases a with _ | _ | a <;> simp only [hopBack] <;> ext <;> simp only <;> ring
  have ho : (⟨(hopOn a x).x - v.x, (hopOn a x).y - v.y, (hopOn a x).z - v.z⟩ : V3) =
      hopOn a ⟨x.x - v.x, x.y - v.y, x.z - v.z⟩ := by
    rcases a with _ | _ | a <;> simp only [hopOn] <;> ext <;> simp only <;> ring
  simp only [recordF, movedBy, hb, ho]

theorem the_records_of_two_patterns_added (as : List ℕ) (Q1 Q2 : V3 → Num4) :
    runF as (addedTo Q1 Q2) = addedTo (runF as Q1) (runF as Q2) := by
  induction as generalizing Q1 Q2 with
  | nil => rfl
  | cons a rest ih =>
    simp only [runF]
    rw [a_record_of_two_patterns_added, ih]

theorem the_records_of_a_pattern_moved (as : List ℕ) (v : V3) (Q : V3 → Num4) :
    runF as (movedBy v Q) = movedBy v (runF as Q) := by
  induction as generalizing Q with
  | nil => rfl
  | cons a rest ih =>
    simp only [runF]
    rw [a_record_of_a_pattern_moved, ih]

theorem the_start_at_two_places_is_the_turned_number_at_each_and_nothing_elsewhere :
    turnedStartAtTwoPlaces ⟨0, 0, 0⟩ = ⟨1, 0, 1, 0⟩ ∧ turnedStartAtTwoPlaces ⟨0, 2, 0⟩ = ⟨1, 0, 1, 0⟩ ∧
      ∀ x : V3, x ≠ ⟨0, 0, 0⟩ → x ≠ ⟨0, 2, 0⟩ → turnedStartAtTwoPlaces x = ⟨0, 0, 0, 0⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro x h1 h2
  have n1 : ¬ ((0, 0, 0) : ℤ × ℤ × ℤ) = (x.x, x.y, x.z) := by
    intro hh
    apply h1
    simp only [Prod.mk.injEq] at hh
    ext <;> simp only <;> omega
  have n2 : ¬ ((0, 0, 0) : ℤ × ℤ × ℤ) = (x.x - 0, x.y - 2, x.z - 0) := by
    intro hh
    apply h2
    simp only [Prod.mk.injEq] at hh
    ext <;> simp only <;> omega
  simp only [turnedStartAtTwoPlaces, addedTo, movedBy, atEveryPlace, totalAt, if_neg n1, if_neg n2]
  rfl

theorem after_eighteen_records_from_two_places_the_number_at_one_place :
    runF [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0] turnedStartAtTwoPlaces ⟨-2, -4, 2⟩ =
      ⟨4096, -12288, 8192, -24576⟩ := by
  have e18 : runF [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0]
      (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) = atEveryPlace (unflatL patAfter18) := by
    rw [← eighteen_records_from_the_turned_start_give_the_pattern_listed,
      the_records_of_the_list_model_are_the_records_on_a_number_at_every_place]
  unfold turnedStartAtTwoPlaces
  rw [the_records_of_two_patterns_added, the_records_of_a_pattern_moved, e18]
  decide +kernel

theorem the_spare_of_that_number_is_below_nothing :
    sparePlus ⟨4096, -12288, 8192, -24576⟩ < 0 := by decide

theorem at_the_end_of_the_third_cycle_on_file_from_two_places_the_spare_is_below_nothing :
    ∃ q : Num4,
      h6scale 64 (cycleOnFile (cycleOnFile (cycleOnFile (laidOnAll 0 turnedStartAtTwoPlaces)))
        ⟨-2, -4, 2⟩) = laidOn 0 q ∧ sparePlus q < 0 := by
  have h := any_number_of_cycles_on_file_are_that_many_cycles_of_the_model 3 turnedStartAtTwoPlaces
  refine ⟨_, congrFun h ⟨-2, -4, 2⟩, ?_⟩
  show sparePlus (runF [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0] turnedStartAtTwoPlaces
    ⟨-2, -4, 2⟩) < 0
  rw [after_eighteen_records_from_two_places_the_number_at_one_place]
  exact the_spare_of_that_number_is_below_nothing

end APFPaper6.TurnRule3
