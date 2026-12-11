/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_at_the_end_of_each_of_the_first_three_cycles_a_bound_on_the_cross_numbers_holds_at_every_place_and_inside_a_cycle_it_is_broken
title: From the turned start, at the end of each of the first three cycles of the rule on file, at every place of the grid, the weight plus twice the first cross number is not less than twice the second cross number either way round; after fifteen records, inside the third cycle, it is less at one place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 18:56 HST: "yes", to this seat's question "Shall I test next whether
 every turn between is reached to a set fineness, against the other seat's continuity definition?"
 A direction; no ruling. Def_APFPaper6_TheSpareOfANumberAtAPlace (this pass), SUPPLIED. The theorem
 files of pass 138 (the model's eighteen records) and pass 139 (the model is the rule on file). The
 K layer's two cross numbers (Def_APFPaper5_K3_TwoComponents) and pass 133's heldOfNum. The machine
 runs of this pass, which found the bound.
consumes_inputs: none.
statement: (the_spare_of_a_number_read_in_the_K_layer) for the held state pass 133 reads a number
 as, spareLess is the sum of the four squares plus twice the first cross number less twice the
 second, and sparePlus the same plus twice the second. (nothing_is_listed_at_a_place_not_in_the_list,
 what_holds_of_every_listed_number_holds_of_the_total_at_every_place) for a list that names no place
 twice, what holds of nothing and of every listed number holds of the list's total at every place.
 (six_records_from_the_turned_start_give_the_pattern_listed, twelve_records_…, fifteen_records_…)
 the model's first six, twelve and fifteen records from the start give the listed patterns.
 (after_six_records_the_spare_is_never_below_nothing_at_any_place, after_twelve_…, after_eighteen_…)
 at every place of the grid the model's number after six, twelve and eighteen records has neither
 spare below nothing. (at_the_end_of_the_first_cycle_on_file_the_spare_is_never_below_nothing,
 …_second_…, …_third_…) so at every place the pattern of the rule on file after one, two and three
 cycles from the start on file, times four, sixteen and sixty-four, is a number laid on the first
 axis with neither spare below nothing. (after_twelve_records_the_spare_is_nothing_at_one_place) at
 the place (0, -4, -4) after twelve records the number is (256, -256, 256, -256) and its sparePlus
 is nothing. (after_fifteen_records_the_spare_is_below_nothing_at_one_place) at the place
 (-4, -5, 2) after fifteen records the number is (1024, -2048, 1024, -2048) and its sparePlus is
 below nothing.
reading: read at the end of a cycle, the two headings' parts are never turned against each other
 into two caps of an eighth turn about two directions of the mark; read inside a cycle they are.
not_claimed: THAT THE BOUND HOLDS AT THE END OF EVERY CYCLE. That is by machine, to 144 records. Why
 it holds. That every turn between is reached to any fineness: by machine. Anything on the second
 and third parts of the continuity clause. A chance. Born. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TheSpareOfANumberAtAPlace
import Theorems.Thm_APFPaper6_the_model_of_the_rule_is_the_rule_on_file_with_a_doubling_at_each_record_straight_on

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

theorem the_spare_of_a_number_read_in_the_K_layer (q : Num4) :
    ((spareLess q : ℤ) : ℝ) =
        (heldOfNum q).a1 ^ 2 + (heldOfNum q).a2 ^ 2 + (heldOfNum q).b1 ^ 2 + (heldOfNum q).b2 ^ 2 +
          2 * crossRe (heldOfNum q) - 2 * crossIm (heldOfNum q) ∧
      ((sparePlus q : ℤ) : ℝ) =
        (heldOfNum q).a1 ^ 2 + (heldOfNum q).a2 ^ 2 + (heldOfNum q).b1 ^ 2 + (heldOfNum q).b2 ^ 2 +
          2 * crossRe (heldOfNum q) + 2 * crossIm (heldOfNum q) := by
  constructor <;> simp only [spareLess, sparePlus, heldOfNum, heldOf, crossRe, crossIm] <;>
    push_cast <;> ring

theorem nothing_is_listed_at_a_place_not_in_the_list (p : ℤ × ℤ × ℤ)
    (l : List ((ℤ × ℤ × ℤ) × Num4)) (h : p ∉ l.map (·.1)) : totalAt p l = ⟨0, 0, 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    have hne : ¬ e.1 = p := fun hh => h.1 hh.symm
    simp only [totalAt, if_neg hne]
    exact ih h.2

theorem what_holds_of_every_listed_number_holds_of_the_total_at_every_place (C : Num4 → Prop)
    (h0 : C ⟨0, 0, 0, 0⟩) (l : List ((ℤ × ℤ × ℤ) × Num4)) (hnd : (l.map (·.1)).Nodup)
    (hb : ∀ e ∈ l, C e.2) (p : ℤ × ℤ × ℤ) : C (totalAt p l) := by
  induction l with
  | nil => exact h0
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrest : ∀ e' ∈ rest, C e'.2 := fun e' he' => hb e' (List.mem_cons_of_mem e he')
    by_cases h : e.1 = p
    · have hz : totalAt p rest = ⟨0, 0, 0, 0⟩ :=
        nothing_is_listed_at_a_place_not_in_the_list p rest (h ▸ hnd.1)
      have he : totalAt p (e :: rest) = e.2 := by
        simp only [totalAt, if_pos h, hz]
        ext <;> simp [numPlus]
      rw [he]
      exact hb e (List.mem_cons_self)
    · have he : totalAt p (e :: rest) = totalAt p rest := by simp only [totalAt, if_neg h]
      rw [he]
      exact ih hnd.2 hrest

theorem six_records_from_the_turned_start_give_the_pattern_listed :
    runL [1, 2, 2, 1, 0, 0] [((0, 0, 0), ⟨1, 0, 1, 0⟩)] = unflatL patAfter6 := by
  have h0 : ([((0, 0, 0), ⟨1, 0, 1, 0⟩)] : List ((ℤ × ℤ × ℤ) × Num4)) = unflatL patAfter0 := rfl
  rw [h0]
  simp only [runL, record_1_of_eighteen, record_2_of_eighteen, record_3_of_eighteen,
    record_4_of_eighteen, record_5_of_eighteen, record_6_of_eighteen]

theorem twelve_records_from_the_turned_start_give_the_pattern_listed :
    runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0] [((0, 0, 0), ⟨1, 0, 1, 0⟩)] = unflatL patAfter12 := by
  have h0 : ([((0, 0, 0), ⟨1, 0, 1, 0⟩)] : List ((ℤ × ℤ × ℤ) × Num4)) = unflatL patAfter0 := rfl
  rw [h0]
  simp only [runL, record_1_of_eighteen, record_2_of_eighteen, record_3_of_eighteen,
    record_4_of_eighteen, record_5_of_eighteen, record_6_of_eighteen, record_7_of_eighteen,
    record_8_of_eighteen, record_9_of_eighteen, record_10_of_eighteen, record_11_of_eighteen,
    record_12_of_eighteen]

theorem fifteen_records_from_the_turned_start_give_the_pattern_listed :
    runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2] [((0, 0, 0), ⟨1, 0, 1, 0⟩)] =
      unflatL patAfter15 := by
  have h0 : ([((0, 0, 0), ⟨1, 0, 1, 0⟩)] : List ((ℤ × ℤ × ℤ) × Num4)) = unflatL patAfter0 := rfl
  rw [h0]
  simp only [runL, record_1_of_eighteen, record_2_of_eighteen, record_3_of_eighteen,
    record_4_of_eighteen, record_5_of_eighteen, record_6_of_eighteen, record_7_of_eighteen,
    record_8_of_eighteen, record_9_of_eighteen, record_10_of_eighteen, record_11_of_eighteen,
    record_12_of_eighteen, record_13_of_eighteen, record_14_of_eighteen, record_15_of_eighteen]

theorem after_six_records_the_spare_is_never_below_nothing_at_any_place (x : V3) :
    0 ≤ spareLess (atEveryPlace (unflatL patAfter6) x) ∧
      0 ≤ sparePlus (atEveryPlace (unflatL patAfter6) x) := by
  have hnd : ((unflatL patAfter6).map (·.1)).Nodup := by decide +kernel
  have hb : ∀ e ∈ unflatL patAfter6, 0 ≤ spareLess e.2 ∧ 0 ≤ sparePlus e.2 := by decide +kernel
  exact what_holds_of_every_listed_number_holds_of_the_total_at_every_place
    (fun q => 0 ≤ spareLess q ∧ 0 ≤ sparePlus q) (by decide) _ hnd hb _

theorem after_twelve_records_the_spare_is_never_below_nothing_at_any_place (x : V3) :
    0 ≤ spareLess (atEveryPlace (unflatL patAfter12) x) ∧
      0 ≤ sparePlus (atEveryPlace (unflatL patAfter12) x) := by
  have hnd : ((unflatL patAfter12).map (·.1)).Nodup := by decide +kernel
  have hb : ∀ e ∈ unflatL patAfter12, 0 ≤ spareLess e.2 ∧ 0 ≤ sparePlus e.2 := by decide +kernel
  exact what_holds_of_every_listed_number_holds_of_the_total_at_every_place
    (fun q => 0 ≤ spareLess q ∧ 0 ≤ sparePlus q) (by decide) _ hnd hb _

theorem after_eighteen_records_the_spare_is_never_below_nothing_at_any_place (x : V3) :
    0 ≤ spareLess (atEveryPlace (unflatL patAfter18) x) ∧
      0 ≤ sparePlus (atEveryPlace (unflatL patAfter18) x) := by
  have hnd : ((unflatL patAfter18).map (·.1)).Nodup := by decide +kernel
  have hb : ∀ e ∈ unflatL patAfter18, 0 ≤ spareLess e.2 ∧ 0 ≤ sparePlus e.2 := by decide +kernel
  exact what_holds_of_every_listed_number_holds_of_the_total_at_every_place
    (fun q => 0 ≤ spareLess q ∧ 0 ≤ sparePlus q) (by decide) _ hnd hb _

theorem at_the_end_of_the_first_cycle_on_file_the_spare_is_never_below_nothing (x : V3) :
    ∃ q : Num4, h6scale 4 (cycleOnFile startOnFile x) = laidOn 0 q ∧
      0 ≤ spareLess q ∧ 0 ≤ sparePlus q := by
  have h := any_number_of_cycles_on_file_are_that_many_cycles_of_the_model 1
    (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)])
  have e : (runF [1, 2, 2, 1, 0, 0])^[1] (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) =
      atEveryPlace (unflatL patAfter6) := by
    rw [← six_records_from_the_turned_start_give_the_pattern_listed,
      the_records_of_the_list_model_are_the_records_on_a_number_at_every_place]
    rfl
  rw [e, ← the_start_on_file_is_the_turned_start_of_the_model_laid_on_the_first_axis] at h
  exact ⟨atEveryPlace (unflatL patAfter6) x, congrFun h x,
    after_six_records_the_spare_is_never_below_nothing_at_any_place x⟩

theorem at_the_end_of_the_second_cycle_on_file_the_spare_is_never_below_nothing (x : V3) :
    ∃ q : Num4, h6scale 16 (cycleOnFile (cycleOnFile startOnFile) x) = laidOn 0 q ∧
      0 ≤ spareLess q ∧ 0 ≤ sparePlus q := by
  have h := any_number_of_cycles_on_file_are_that_many_cycles_of_the_model 2
    (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)])
  have e : (runF [1, 2, 2, 1, 0, 0])^[2] (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) =
      atEveryPlace (unflatL patAfter12) := by
    rw [← twelve_records_from_the_turned_start_give_the_pattern_listed,
      the_records_of_the_list_model_are_the_records_on_a_number_at_every_place]
    rfl
  rw [e, ← the_start_on_file_is_the_turned_start_of_the_model_laid_on_the_first_axis] at h
  exact ⟨atEveryPlace (unflatL patAfter12) x, congrFun h x,
    after_twelve_records_the_spare_is_never_below_nothing_at_any_place x⟩

theorem at_the_end_of_the_third_cycle_on_file_the_spare_is_never_below_nothing (x : V3) :
    ∃ q : Num4, h6scale 64 (cycleOnFile (cycleOnFile (cycleOnFile startOnFile)) x) = laidOn 0 q ∧
      0 ≤ spareLess q ∧ 0 ≤ sparePlus q :=
  ⟨atEveryPlace (unflatL patAfter18) x,
    congrFun
      sixty_four_times_three_cycles_on_file_from_the_start_is_the_listed_pattern_laid_on_the_first_axis
      x,
    after_eighteen_records_the_spare_is_never_below_nothing_at_any_place x⟩

theorem after_twelve_records_the_spare_is_nothing_at_one_place :
    numAt (0, -4, -4) (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0] [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) =
        ⟨256, -256, 256, -256⟩ ∧ sparePlus ⟨256, -256, 256, -256⟩ = 0 := by
  rw [twelve_records_from_the_turned_start_give_the_pattern_listed]
  decide +kernel

theorem after_fifteen_records_the_spare_is_below_nothing_at_one_place :
    numAt (-4, -5, 2)
        (runL [1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2] [((0, 0, 0), ⟨1, 0, 1, 0⟩)]) =
        ⟨1024, -2048, 1024, -2048⟩ ∧ sparePlus ⟨1024, -2048, 1024, -2048⟩ < 0 := by
  rw [fifteen_records_from_the_turned_start_give_the_pattern_listed]
  decide +kernel

end APFPaper6.TurnRule3
