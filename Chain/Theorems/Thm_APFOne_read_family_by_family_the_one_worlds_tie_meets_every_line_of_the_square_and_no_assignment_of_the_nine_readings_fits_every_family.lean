/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_read_family_by_family_the_one_worlds_tie_meets_every_line_of_the_square_and_no_assignment_of_the_nine_readings_fits_every_family
title: Read family by family, the one world's tie meets every line of the square: whatever can be found in turn on a line keeps that line's count, every line has something to find, the pair is found opposed along X, Z and Y, and each way is found on either side; and no one value for each of the nine readings fits every family, while the one world meets every declared form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:21 Pacific: "Good - proceed as advised" (call 28 of pass 225).
 A ruling on call 28. Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily.
 Thm_APFB06_on_a_square_of_readings_of_a_pair_every_five_lines_can_be_held_all_six_cannot_and_the_singlet_holds_the_pair_opposed_along_each_axis_with_each_member_raw
 (no_state_is_allowed_by_all_six_lines). Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form.
 Abramsky, Mansfield and Barbosa (QPL 2011): contextuality as an obstruction to a global section.
status: Every statement is about the SUPPLIED one world at its occupant and the SUPPLIED readings of
 Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily. Nothing is derived from the inputs. The declared
 forms met are the six live ones and B03 and B05 as derived statements; B06 fidelity NOT CERTIFIED. What
 is shown is which values can be found, not how often.
statement: in words.
 1. On every line, whatever three values can be found in turn from the tie keep the line's count: even on
    the rows and the first two columns, odd on the last.
 2. On every line something can be found.
 3. On the last column only one thing can be found: the pair opposed along X, along Z and along Y.
 4. On the first two rows, the first way can be found on either side and the second is then found on the
    other.
 5. No one value for each of the nine readings has its three values found in turn on every line.
 6. The one world meets every declared form, and at its occupant's tie 5 holds.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily
import Theorems.Thm_APFB06_on_a_square_of_readings_of_a_pair_every_five_lines_can_be_held_all_six_cannot_and_the_singlet_holds_the_pair_opposed_along_each_axis_with_each_member_raw
import Theorems.Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper1.RecordOccupant APFB06.ByTheTie
open APFB06.ByTheTie.Square APFPaper6.TwoWays

namespace APFOne.TheSquare

theorem found_on_a_line_reads_three_values (isRow : Bool) (k : Fin 3) (J : Joint2) (v : Fin 3 → Bool) :
    foundOnLine isRow k J v = foundOnLine isRow k J ![v 0, v 1, v 2] := rfl

/-- 1. On every line, whatever can be found in turn from the tie keeps the line's count. -/
theorem on_every_line_what_is_found_from_the_tie_keeps_the_lines_count (isRow : Bool) (k : Fin 3)
    (v : Fin 3 → Bool) (h : foundOnLine isRow k singlet v) :
    xor (xor (v 0) (v 1)) (v 2) = lineTarget isRow k := by
  rw [found_on_a_line_reads_three_values] at h
  revert h
  generalize v 0 = a
  generalize v 1 = b
  generalize v 2 = c
  revert a b c
  cases isRow <;> fin_cases k <;> decide

/-- 2. On every line something can be found. -/
theorem on_every_line_something_can_be_found (isRow : Bool) (k : Fin 3) :
    ∃ v : Fin 3 → Bool, foundOnLine isRow k singlet v := by
  cases isRow
  · fin_cases k
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![false, false, false], by decide⟩
    · exact ⟨![true, true, true], by decide⟩
  · fin_cases k
    · exact ⟨![false, true, true], by decide⟩
    · exact ⟨![false, true, true], by decide⟩
    · exact ⟨![false, true, true], by decide⟩

/-- 3. On the last column only the pair opposed along X, Z and Y can be found. -/
theorem on_the_last_column_the_pair_is_found_opposed_along_X_Z_and_Y_and_nothing_else
    (v : Fin 3 → Bool) : foundOnLine false 2 singlet v ↔ (v 0 = true ∧ v 1 = true ∧ v 2 = true) := by
  rw [found_on_a_line_reads_three_values]
  generalize v 0 = a
  generalize v 1 = b
  generalize v 2 = c
  revert a b c
  decide

/-- 4. On the first two rows the first way is found on either side and the second on the other. -/
theorem on_the_first_two_rows_the_first_way_is_found_either_way_and_the_second_the_other
    (k : Fin 2) (a : Bool) :
    foundOnLine true k.castSucc singlet ![a, !a, true] ∧ ¬ foundOnLine true k.castSucc singlet ![a, a, true] := by
  fin_cases k <;> cases a <;> decide

/-- 5. No one value for each of the nine readings has its values found in turn on every line. -/
theorem no_assignment_of_the_nine_readings_fits_every_family_read_from_the_tie :
    ¬ ∃ x : SqS, ∀ (isRow : Bool) (k : Fin 3), foundOnLine isRow k singlet (fun i => x (lineCell isRow k i)) := by
  rintro ⟨x, hx⟩
  have hl : ∀ (isRow : Bool) (k : Fin 3), linePar isRow k x = lineTarget isRow k := by
    intro isRow k
    have := on_every_line_what_is_found_from_the_tie_keeps_the_lines_count isRow k _ (hx isRow k)
    cases isRow <;> exact this
  have hall : x ∈ allowed allowsSq lines := by
    intro r hr
    simp only [lines, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hl _ _
  rw [no_state_is_allowed_by_all_six_lines] at hall
  exact hall

/-- 6. The one world meets every declared form, and at its occupant's tie no assignment of the nine
readings fits every family. -/
theorem the_one_world_meets_every_declared_form_and_at_its_tie_no_assignment_fits_every_family
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    (SevenHold C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
        wholeRes calibration maint suff uses (fun _ _ => True)
        (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ))) ∧
      ¬ ∃ x : SqS, ∀ (isRow : Bool) (k : Fin 3),
        foundOnLine isRow k (APFOne.ByTheTie.jointAtTheTie p0) (fun i => x (lineCell isRow k i)) := by
  refine ⟨the_one_world_meets_all_eight_declared_forms_in_every_context C hC p0, ?_⟩
  rw [APFOne.ByTheTie.the_joint_at_the_tie_is_the_antisymmetric_joint]
  exact no_assignment_of_the_nine_readings_fits_every_family_read_from_the_tie

end APFOne.TheSquare
