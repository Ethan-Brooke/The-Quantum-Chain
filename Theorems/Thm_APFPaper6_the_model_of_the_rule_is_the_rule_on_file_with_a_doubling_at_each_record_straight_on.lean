/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_model_of_the_rule_is_the_rule_on_file_with_a_doubling_at_each_record_straight_on
title: A pattern of the rule on file that is a number at every place laid on an axis stays one under every record of the cycle, the number moving by the model's record, doubled at a record straight on; so the model on a list is the rule on file, and after three cycles from the turned start the rule on file has the two-part number (384, 128 | 768, -256) at the place two back, two on and six back
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 18:39 HST: "yes", to this seat's question "Shall I type next that the
 model is the rule on file?" A direction; no ruling. Def_APFPaper6_TheModelLaidOnTheHeadings (this
 pass), SUPPLIED. Def_APFPaper6_OneAxisRule (pass 74) and Def_APFPaper6_ThereAndBack (pass 75): the
 records fieldStep3N, fieldStep3P, fieldStep3S of the rule on file, as filed. The theorem file of
 pass 138, whose eighteen records of the model are used. Def_APFPaper6_PlaceAsCarrier (pass 81),
 whose heldOf reads a two-part number on the first axis as a held state of the K layer.
consumes_inputs: none.
statement: (a_record_onto_the_next_axis_from_the_first, _from_the_second, _from_the_third) the
 record of the rule on file onto the next axis takes a number at every place laid on an axis to the
 model's record of that number along the next axis, laid on the next axis.
 (a_record_onto_the_axis_before_from_the_second, _from_the_third, _from_the_first) the same for the
 record onto the axis before. (twice_a_record_straight_on_along_the_first, _second, _third) twice
 the record straight on of a number laid on an axis is the model's record of it along that axis,
 laid on that axis. (a_record_onto_the_next_axis_of_a_pattern_times_a_whole_number and the two
 after it, a_cycle_on_file_of_a_pattern_times_a_whole_number, any_number_of_cycles_on_file_of_a_pattern_times_a_whole_number)
 the records and the cycle pass a whole-number multiple through.
 (a_pattern_times_two_whole_numbers_in_turn) a pattern times one whole number and then another is
 the pattern times their product.
 (four_times_one_cycle_on_file_is_one_cycle_of_the_model) four times one cycle on file of a number
 laid on the first axis is the model's six records of it, laid on the first axis.
 (any_number_of_cycles_on_file_are_that_many_cycles_of_the_model) the same for any number n of
 cycles, with four to the power n. (the_total_at_a_place_after_one_more_number,
 a_hop_on_arrives_where_a_hop_back_from_there_began, the_total_at_a_place_after_a_record_begun_from_any_list,
 a_record_of_the_list_model_is_a_record_on_a_number_at_every_place, the_records_of_the_list_model_are_the_records_on_a_number_at_every_place)
 a record of the model on a list, read as a number at every place, is the record on a number at
 every place; so for any list of axes. (the_start_on_file_is_the_turned_start_of_the_model_laid_on_the_first_axis)
 the start on file is the model's start laid on the first axis.
 (the_model_laid_on_the_first_axis_is_twice_its_two_part_number) the model's number q laid on the
 first axis is the two-part number (2r, 2x | 2y, -2z) on the first axis.
 (sixty_four_times_three_cycles_on_file_from_the_start_is_the_listed_pattern_laid_on_the_first_axis)
 sixty-four times three cycles on file from the start is the last listed pattern of pass 138 laid
 on the first axis. (a_pattern_times_sixty_four_loses_nothing) a pattern at a place is fixed by
 sixty-four times it. (after_three_cycles_the_rule_on_file_has_this_two_part_number_at_one_place)
 after three cycles on file from the start, the pattern at the place (-2, 2, -6) is the two-part
 number (384, 128 | 768, -256) on the first axis and nothing on the other four headings.
 (read_in_the_K_layer_that_two_part_number_has_its_cross_numbers_in_the_ratio_four_to_three) for the
 held state that two-part number is: three times the first cross number, squared, is four times the
 second, squared, and neither is nothing.
reading: the model of passes 136 and 138 is the rule on file. The doubling at a record straight on
 is one number for the whole pattern, so it changes no ratio. The 3-4-5 turn of pass 138 is in the
 rule on file as filed.
not_claimed: that every turn between is reached. That the weight at that place is large. That the
 rule on file is the ledger's rule. Anything for a pattern that is not a number at every place laid
 on one axis. A chance. Born. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TheModelLaidOnTheHeadings
import Theorems.Thm_APFPaper6_after_eighteen_records_the_model_of_the_rule_has_the_three_four_five_turn_between_at_one_place
import Mathlib.Tactic.SplitIfs
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

theorem a_record_onto_the_next_axis_from_the_first (Q : V3 → Num4) :
    fieldStep3N (laidOnAll 0 Q) = laidOnAll 1 (recordF 1 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem a_record_onto_the_next_axis_from_the_second (Q : V3 → Num4) :
    fieldStep3N (laidOnAll 1 Q) = laidOnAll 2 (recordF 2 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem a_record_onto_the_next_axis_from_the_third (Q : V3 → Num4) :
    fieldStep3N (laidOnAll 2 Q) = laidOnAll 0 (recordF 0 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem a_record_onto_the_axis_before_from_the_second (Q : V3 → Num4) :
    fieldStep3P (laidOnAll 1 Q) = laidOnAll 0 (recordF 0 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem a_record_onto_the_axis_before_from_the_third (Q : V3 → Num4) :
    fieldStep3P (laidOnAll 2 Q) = laidOnAll 1 (recordF 1 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem a_record_onto_the_axis_before_from_the_first (Q : V3 → Num4) :
    fieldStep3P (laidOnAll 0 Q) = laidOnAll 2 (recordF 2 Q) := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul, nadd] <;>
    ring

theorem twice_a_record_straight_on_along_the_first (Q : V3 → Num4) :
    scaled 2 (fieldStep3S (laidOnAll 0 Q)) = laidOnAll 0 (recordF 0 Q) := by
  funext x
  ext <;>
    simp only [scaled, h6scale, nscale, fieldStep3S, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul] <;>
    ring

theorem twice_a_record_straight_on_along_the_second (Q : V3 → Num4) :
    scaled 2 (fieldStep3S (laidOnAll 1 Q)) = laidOnAll 1 (recordF 1 Q) := by
  funext x
  ext <;>
    simp only [scaled, h6scale, nscale, fieldStep3S, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul] <;>
    ring

theorem twice_a_record_straight_on_along_the_third (Q : V3 → Num4) :
    scaled 2 (fieldStep3S (laidOnAll 2 Q)) = laidOnAll 2 (recordF 2 Q) := by
  funext x
  ext <;>
    simp only [scaled, h6scale, nscale, fieldStep3S, laidOnAll, laidOn, recordF, hopBack, hopOn, numPlus, numMinus, sideOf, axisUnit, qmul] <;>
    ring

theorem a_record_onto_the_next_axis_of_a_pattern_times_a_whole_number (c : ℤ) (ψ : V3 → Headings6) :
    fieldStep3N (scaled c ψ) = scaled c (fieldStep3N ψ) := by
  funext x
  ext <;> simp only [scaled, h6scale, nscale, fieldStep3N, tableStep3N, qmul, nadd] <;> ring

theorem a_record_onto_the_axis_before_of_a_pattern_times_a_whole_number (c : ℤ) (ψ : V3 → Headings6) :
    fieldStep3P (scaled c ψ) = scaled c (fieldStep3P ψ) := by
  funext x
  ext <;> simp only [scaled, h6scale, nscale, fieldStep3P, tableStep3P, qmul, nadd] <;> ring

theorem a_record_straight_on_of_a_pattern_times_a_whole_number (c : ℤ) (ψ : V3 → Headings6) :
    fieldStep3S (scaled c ψ) = scaled c (fieldStep3S ψ) := by
  funext x
  ext <;> simp only [scaled, h6scale, nscale, fieldStep3S]

theorem a_pattern_times_two_whole_numbers_in_turn (a b : ℤ) (ψ : V3 → Headings6) :
    scaled a (scaled b ψ) = scaled (a * b) ψ := by
  funext x
  ext <;> simp only [scaled, h6scale, nscale] <;> ring

theorem a_cycle_on_file_of_a_pattern_times_a_whole_number (c : ℤ) (ψ : V3 → Headings6) :
    cycleOnFile (scaled c ψ) = scaled c (cycleOnFile ψ) := by
  simp only [cycleOnFile, a_record_onto_the_next_axis_of_a_pattern_times_a_whole_number,
    a_record_onto_the_axis_before_of_a_pattern_times_a_whole_number,
    a_record_straight_on_of_a_pattern_times_a_whole_number]

theorem any_number_of_cycles_on_file_of_a_pattern_times_a_whole_number (n : ℕ) (c : ℤ)
    (ψ : V3 → Headings6) : cycleOnFile^[n] (scaled c ψ) = scaled c (cycleOnFile^[n] ψ) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      a_cycle_on_file_of_a_pattern_times_a_whole_number, ih]

theorem four_times_one_cycle_on_file_is_one_cycle_of_the_model (Q : V3 → Num4) :
    scaled 4 (cycleOnFile (laidOnAll 0 Q)) = laidOnAll 0 (runF [1, 2, 2, 1, 0, 0] Q) := by
  have e : scaled 4 (fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S
        (laidOnAll 2 (recordF 2 (recordF 1 Q))))))) =
      scaled 2 (fieldStep3S (fieldStep3P (fieldStep3P (scaled 2 (fieldStep3S
        (laidOnAll 2 (recordF 2 (recordF 1 Q)))))))) := by
    rw [a_record_onto_the_axis_before_of_a_pattern_times_a_whole_number,
      a_record_onto_the_axis_before_of_a_pattern_times_a_whole_number,
      a_record_straight_on_of_a_pattern_times_a_whole_number,
      a_pattern_times_two_whole_numbers_in_turn]
    rfl
  unfold cycleOnFile
  rw [a_record_onto_the_next_axis_from_the_first, a_record_onto_the_next_axis_from_the_second, e,
    twice_a_record_straight_on_along_the_third, a_record_onto_the_axis_before_from_the_third,
    a_record_onto_the_axis_before_from_the_second, twice_a_record_straight_on_along_the_first]
  rfl

theorem any_number_of_cycles_on_file_are_that_many_cycles_of_the_model (n : ℕ) (Q : V3 → Num4) :
    scaled (4 ^ n) (cycleOnFile^[n] (laidOnAll 0 Q)) =
      laidOnAll 0 ((runF [1, 2, 2, 1, 0, 0])^[n] Q) := by
  induction n generalizing Q with
  | zero =>
    funext x
    ext <;> simp only [scaled, h6scale, nscale, Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ,
      ← a_pattern_times_two_whole_numbers_in_turn,
      ← any_number_of_cycles_on_file_of_a_pattern_times_a_whole_number,
      four_times_one_cycle_on_file_is_one_cycle_of_the_model, ih]

theorem the_total_at_a_place_after_one_more_number (p p' : ℤ × ℤ × ℤ) (q : Num4)
    (l : List ((ℤ × ℤ × ℤ) × Num4)) :
    totalAt p (addAt p' q l) = if p' = p then numPlus q (totalAt p l) else totalAt p l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    unfold addAt
    split_ifs with h h2 h2
    · subst h
      simp only [totalAt, h2, if_true]
      ext <;> simp only [numPlus] <;> ring
    · subst h
      simp only [totalAt, h2, if_false]
    · simp only [totalAt, ih, if_pos h2]
      split_ifs <;> first | rfl | (ext <;> simp only [numPlus] <;> ring)
    · simp only [totalAt, ih, if_neg h2]

theorem a_hop_on_arrives_where_a_hop_back_from_there_began (a : ℕ) (p q : ℤ × ℤ × ℤ) :
    (hopL a 1 q = p ↔ q = hopL a (-1) p) ∧ (hopL a (-1) q = p ↔ q = hopL a 1 p) := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  rcases a with _ | _ | a <;> simp only [hopL, Prod.mk.injEq] <;>
    refine ⟨⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩, ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩⟩ <;>
    omega

theorem the_total_at_a_place_after_a_record_begun_from_any_list (a : ℕ) (p : ℤ × ℤ × ℤ)
    (l acc : List ((ℤ × ℤ × ℤ) × Num4)) :
    totalAt p (l.foldl (fun acc e => addAt (hopL a (-1) e.1) (numMinus e.2 (sideOf a e.2))
        (addAt (hopL a 1 e.1) (numPlus e.2 (sideOf a e.2)) acc)) acc) =
      numPlus (totalAt p acc)
        (numPlus
          (numPlus (totalAt (hopL a (-1) p) l) (sideOf a (totalAt (hopL a (-1) p) l)))
          (numMinus (totalAt (hopL a 1 p) l) (sideOf a (totalAt (hopL a 1 p) l)))) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl, totalAt]
    ext <;> simp only [numPlus, numMinus, sideOf, qmul] <;> ring
  | cons e rest ih =>
    simp only [List.foldl]
    rw [ih, the_total_at_a_place_after_one_more_number, the_total_at_a_place_after_one_more_number]
    simp only [totalAt, (a_hop_on_arrives_where_a_hop_back_from_there_began a p e.1).1,
      (a_hop_on_arrives_where_a_hop_back_from_there_began a p e.1).2]
    split_ifs <;> (ext <;> simp only [numPlus, numMinus, sideOf, qmul] <;> ring)

theorem a_record_of_the_list_model_is_a_record_on_a_number_at_every_place (a : ℕ)
    (l : List ((ℤ × ℤ × ℤ) × Num4)) : atEveryPlace (recordL a l) = recordF a (atEveryPlace l) := by
  funext x
  have hb : hopL a (-1) (x.x, x.y, x.z) = ((hopBack a x).x, (hopBack a x).y, (hopBack a x).z) := by
    rcases a with _ | _ | a <;> simp only [hopL, hopBack, sub_eq_add_neg]
  have ho : hopL a 1 (x.x, x.y, x.z) = ((hopOn a x).x, (hopOn a x).y, (hopOn a x).z) := by
    rcases a with _ | _ | a <;> simp only [hopL, hopOn]
  simp only [atEveryPlace, recordL, recordF]
  rw [the_total_at_a_place_after_a_record_begun_from_any_list, hb, ho]
  ext <;> simp only [totalAt, numPlus] <;> ring

theorem the_records_of_the_list_model_are_the_records_on_a_number_at_every_place (as : List ℕ)
    (l : List ((ℤ × ℤ × ℤ) × Num4)) : atEveryPlace (runL as l) = runF as (atEveryPlace l) := by
  induction as generalizing l with
  | nil => rfl
  | cons a rest ih =>
    simp only [runL, runF]
    rw [ih, a_record_of_the_list_model_is_a_record_on_a_number_at_every_place]

theorem the_start_on_file_is_the_turned_start_of_the_model_laid_on_the_first_axis :
    startOnFile = laidOnAll 0 (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) := by
  funext x
  by_cases h : x = ⟨0, 0, 0⟩
  · subst h
    ext <;> simp [startOnFile, laidOnAll, atEveryPlace, totalAt, onFirstAxis, laidOn, numPlus, numMinus, sideOf, axisUnit, qmul]
  · have h' : ¬ ((0, 0, 0) : ℤ × ℤ × ℤ) = (x.x, x.y, x.z) := by
      intro hh
      apply h
      simp only [Prod.mk.injEq] at hh
      ext <;> simp only <;> omega
    simp only [startOnFile, h, if_false, laidOnAll, atEveryPlace, totalAt, h']
    ext <;> simp [onFirstAxis, laidOn, numPlus, numMinus, sideOf, axisUnit, qmul]

theorem the_model_laid_on_the_first_axis_is_twice_its_two_part_number (q : Num4) :
    laidOn 0 q = onFirstAxis (2 * q.r) (2 * q.x) (2 * q.y) (-(2 * q.z)) := by
  ext <;> simp only [laidOn, onFirstAxis, numPlus, numMinus, sideOf, axisUnit, qmul] <;> ring

theorem sixty_four_times_three_cycles_on_file_from_the_start_is_the_listed_pattern_laid_on_the_first_axis :
    scaled 64 (cycleOnFile (cycleOnFile (cycleOnFile startOnFile))) =
      laidOnAll 0 (atEveryPlace (unflatL patAfter18)) := by
  have h := any_number_of_cycles_on_file_are_that_many_cycles_of_the_model 3
    (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)])
  have e : (runF [1, 2, 2, 1, 0, 0])^[3] (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) =
      atEveryPlace (unflatL patAfter18) := by
    rw [← eighteen_records_from_the_turned_start_give_the_pattern_listed,
      the_records_of_the_list_model_are_the_records_on_a_number_at_every_place]
    rfl
  rw [e] at h
  rw [the_start_on_file_is_the_turned_start_of_the_model_laid_on_the_first_axis]
  exact h

theorem a_pattern_times_sixty_four_loses_nothing (A B : Headings6)
    (h : h6scale 64 A = h6scale 64 B) : A = B := by
  simp only [h6scale, nscale, Headings6.mk.injEq, Num4.mk.injEq] at h
  ext <;> omega

theorem after_three_cycles_the_rule_on_file_has_this_two_part_number_at_one_place :
    cycleOnFile (cycleOnFile (cycleOnFile startOnFile)) ⟨-2, 2, -6⟩ =
      onFirstAxis 384 128 768 (-256) := by
  have h := congrFun
    sixty_four_times_three_cycles_on_file_from_the_start_is_the_listed_pattern_laid_on_the_first_axis
    ⟨-2, 2, -6⟩
  have t : totalAt (-2, 2, -6) (unflatL patAfter18) = ⟨12288, 4096, 24576, 8192⟩ := by
    decide +kernel
  simp only [scaled, laidOnAll, atEveryPlace, t] at h
  apply a_pattern_times_sixty_four_loses_nothing
  rw [h]
  ext <;> simp [laidOn, h6scale, nscale, onFirstAxis, numPlus, numMinus, sideOf, axisUnit, qmul]

theorem read_in_the_K_layer_that_two_part_number_has_its_cross_numbers_in_the_ratio_four_to_three :
    (3 * crossRe (heldOf 384 128 768 (-256))) ^ 2 = (4 * crossIm (heldOf 384 128 768 (-256))) ^ 2 ∧
      crossRe (heldOf 384 128 768 (-256)) ≠ 0 ∧ crossIm (heldOf 384 128 768 (-256)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [crossRe, crossIm, heldOf] <;> norm_num

end APFPaper6.TurnRule3
