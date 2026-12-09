/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_after_eighteen_records_the_model_of_the_rule_has_the_three_four_five_turn_between_at_one_place
title: In the model of the rule on a list, from the one-heading number one turned by the grid's quarter turn, after eighteen records the number at the place two back, two on and six back is 4096 times (3, 1, 6, 2); and read in the K layer its two cross numbers are in the ratio four to three
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 18:14 HST: "Y", to this seat's question "Shall I type one place where
 the rule makes the 3-4-5 turn after eighteen records, so that result stops being by machine
 only?" A direction; no ruling. Def_APFPaper6_TheRuleInWholeNumbersOnAList (this pass), SUPPLIED.
 Def_APFPaper6_ATurnInPlace (pass 133), whose heldOfNum reads a number at a place as a held state
 of the K layer. The machine run of pass 136.
consumes_inputs: none.
statement: the cycle is second axis, third, third, second, first, first, done three times.
 (the_start_turned_by_the_grids_quarter_turn_is_the_number_one_one) the turn in place by one plus
 the unit of the second axis takes the number one to the number with parts 1, 0, 1, 0.
 (record_1_of_eighteen to record_18_of_eighteen) each record of the model takes the listed pattern
 before it to the listed pattern after it. (eighteen_records_from_the_turned_start_give_the_pattern_listed)
 so the eighteen records from the start give the last listed pattern.
 (after_eighteen_records_from_the_turned_start_the_number_at_one_place) run from that number at
 the place (0, 0, 0), the model has at the place (-2, 2, -6) the number with parts 12288, 4096,
 24576, 8192.
 (read_in_the_K_layer_that_number_has_its_cross_numbers_in_the_ratio_four_to_three) for the held
 state that number is: three times the first cross number, squared, is four times the second,
 squared, and neither is nothing.
reading: the second heading's part is turned against the first's by an angle whose cosine and sine
 are in the ratio four to three: the 3-4-5 turn. It is made by eighteen records of the model from a
 start that a hold of the grid's own headings has turned.
not_claimed: THAT THE MODEL IS THE RULE ON FILE as the filed definitions have it: by machine only.
 That every turn between is reached. That the weight at that place is large. That the rule on file
 is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TheRuleInWholeNumbersOnAList
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

theorem the_start_turned_by_the_grids_quarter_turn_is_the_number_one_one :
    turnInPlace ⟨1, 0, 1, 0⟩ ⟨1, 0, 0, 0⟩ = ⟨1, 0, 1, 0⟩ := by
  ext <;> simp [turnInPlace, qmul]

theorem rows_read_back_are_the_list (l : List ((ℤ × ℤ × ℤ) × Num4)) : unflatL (flatL l) = l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨⟨a, b, c⟩, ⟨r, x, y, z⟩⟩ := e
    show _ :: unflatL (flatL rest) = _ :: rest
    rw [ih]
    rfl

theorem record_1_of_eighteen : recordL 1 (unflatL patAfter0) = unflatL patAfter1 := by
  have h : flatL (recordL 1 (unflatL patAfter0)) = patAfter1 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_2_of_eighteen : recordL 2 (unflatL patAfter1) = unflatL patAfter2 := by
  have h : flatL (recordL 2 (unflatL patAfter1)) = patAfter2 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_3_of_eighteen : recordL 2 (unflatL patAfter2) = unflatL patAfter3 := by
  have h : flatL (recordL 2 (unflatL patAfter2)) = patAfter3 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_4_of_eighteen : recordL 1 (unflatL patAfter3) = unflatL patAfter4 := by
  have h : flatL (recordL 1 (unflatL patAfter3)) = patAfter4 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_5_of_eighteen : recordL 0 (unflatL patAfter4) = unflatL patAfter5 := by
  have h : flatL (recordL 0 (unflatL patAfter4)) = patAfter5 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_6_of_eighteen : recordL 0 (unflatL patAfter5) = unflatL patAfter6 := by
  have h : flatL (recordL 0 (unflatL patAfter5)) = patAfter6 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_7_of_eighteen : recordL 1 (unflatL patAfter6) = unflatL patAfter7 := by
  have h : flatL (recordL 1 (unflatL patAfter6)) = patAfter7 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_8_of_eighteen : recordL 2 (unflatL patAfter7) = unflatL patAfter8 := by
  have h : flatL (recordL 2 (unflatL patAfter7)) = patAfter8 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_9_of_eighteen : recordL 2 (unflatL patAfter8) = unflatL patAfter9 := by
  have h : flatL (recordL 2 (unflatL patAfter8)) = patAfter9 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_10_of_eighteen : recordL 1 (unflatL patAfter9) = unflatL patAfter10 := by
  have h : flatL (recordL 1 (unflatL patAfter9)) = patAfter10 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_11_of_eighteen : recordL 0 (unflatL patAfter10) = unflatL patAfter11 := by
  have h : flatL (recordL 0 (unflatL patAfter10)) = patAfter11 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_12_of_eighteen : recordL 0 (unflatL patAfter11) = unflatL patAfter12 := by
  have h : flatL (recordL 0 (unflatL patAfter11)) = patAfter12 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_13_of_eighteen : recordL 1 (unflatL patAfter12) = unflatL patAfter13 := by
  have h : flatL (recordL 1 (unflatL patAfter12)) = patAfter13 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_14_of_eighteen : recordL 2 (unflatL patAfter13) = unflatL patAfter14 := by
  have h : flatL (recordL 2 (unflatL patAfter13)) = patAfter14 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_15_of_eighteen : recordL 2 (unflatL patAfter14) = unflatL patAfter15 := by
  have h : flatL (recordL 2 (unflatL patAfter14)) = patAfter15 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_16_of_eighteen : recordL 1 (unflatL patAfter15) = unflatL patAfter16 := by
  have h : flatL (recordL 1 (unflatL patAfter15)) = patAfter16 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_17_of_eighteen : recordL 0 (unflatL patAfter16) = unflatL patAfter17 := by
  have h : flatL (recordL 0 (unflatL patAfter16)) = patAfter17 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem record_18_of_eighteen : recordL 0 (unflatL patAfter17) = unflatL patAfter18 := by
  have h : flatL (recordL 0 (unflatL patAfter17)) = patAfter18 := by decide +kernel
  rw [← h, rows_read_back_are_the_list]

theorem eighteen_records_from_the_turned_start_give_the_pattern_listed :
    runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0] [((0, 0, 0), ⟨1, 0, 1, 0⟩)] =
      unflatL patAfter18 := by
  have h0 : ([((0, 0, 0), ⟨1, 0, 1, 0⟩)] : List ((ℤ × ℤ × ℤ) × Num4)) = unflatL patAfter0 := rfl
  rw [h0]
  simp only [runL, record_1_of_eighteen, record_2_of_eighteen, record_3_of_eighteen, record_4_of_eighteen, record_5_of_eighteen, record_6_of_eighteen, record_7_of_eighteen, record_8_of_eighteen, record_9_of_eighteen, record_10_of_eighteen, record_11_of_eighteen, record_12_of_eighteen, record_13_of_eighteen, record_14_of_eighteen, record_15_of_eighteen, record_16_of_eighteen, record_17_of_eighteen, record_18_of_eighteen]

theorem after_eighteen_records_from_the_turned_start_the_number_at_one_place :
    (numAt (-2, 2, -6) (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0]
        [((0, 0, 0), ⟨1, 0, 1, 0⟩)])).r = 12288 ∧
      (numAt (-2, 2, -6) (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0]
        [((0, 0, 0), ⟨1, 0, 1, 0⟩)])).x = 4096 ∧
      (numAt (-2, 2, -6) (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0]
        [((0, 0, 0), ⟨1, 0, 1, 0⟩)])).y = 24576 ∧
      (numAt (-2, 2, -6) (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0]
        [((0, 0, 0), ⟨1, 0, 1, 0⟩)])).z = 8192 := by
  rw [eighteen_records_from_the_turned_start_give_the_pattern_listed]
  decide +kernel

theorem read_in_the_K_layer_that_number_has_its_cross_numbers_in_the_ratio_four_to_three :
    (3 * crossRe (heldOfNum ⟨12288, 4096, 24576, 8192⟩)) ^ 2 =
        (4 * crossIm (heldOfNum ⟨12288, 4096, 24576, 8192⟩)) ^ 2 ∧
      crossRe (heldOfNum ⟨12288, 4096, 24576, 8192⟩) ≠ 0 ∧
      crossIm (heldOfNum ⟨12288, 4096, 24576, 8192⟩) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [crossRe, crossIm, heldOfNum, heldOf] <;> norm_num

end APFPaper6.TurnRule3
