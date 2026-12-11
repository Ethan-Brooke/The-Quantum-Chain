/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_a_tallys_number_is_one_exactly_when_its_differences_are_so_the_end_at_a_place_holds_with_the_differences_and_rests_on_no_reading_of_the_outputs_as_signs
title: A tally's number is one exactly when its differences are; so the end at a place holds with the differences,
 and rests on no reading of the outputs as signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 10:09 Pacific: "Yes", to call 21 (record 116): the
 chain's end at a place is Sib's row 405, statement 10, "two families whose tallies have one number are one
 object". The author, 09:54: "Proceed". Read for this file: Sib's row 405 (lead L15) and her row 407 (leads L12
 and L16), statement 7, the reading is the signs up to one whole scale on each heading; this seat's row 406 (lead
 L2), a tally's differences. Rulings named: B01 as call 7 reads it; call 6 and call 12, the kind of table Sib's
 statement 10 takes. Imported: Sib's row 405.
status: PROVED. Statement 1 is about any two tallies of unit ways. Statement 2 takes the hypotheses of Sib's row
 405, statement 10, as she names them. Statement 3 is about any two whole numbers not nought.
statement: in words. A tally's differences are, for each unit way, how often it is in the tally less how often the
 way crossed on both outputs (its reverse) is.
 1. Two tallies have one number, `numT`, exactly when they have one set of differences.
 2. So the end at a place holds with the differences in place of the number: where every record of a family is a
    count one and two ways at a time by a table the knock keeps and the reverse turns over, two families whose
    tallies have one set of differences are one object, by B01.
 3. A reading of the number with a scale not nought on each heading, as Sib's row 407, statement 7 allows, gives
    one reading exactly when the number is one.
note: What it shows. The end at a place, as ruled at 10:09, says "one number". The number `numT` reads each
 way's outputs as signs, by `numU` and `signZ`. But "one number" is the same relation as "one set of
 differences" (statement 1), and the differences read no output as a sign. So the end does not turn on the choice
 of reading as a sign, nor on which value reads as one, nor on the scale, so long as no scale is nought (statement
 3). `numT` is under the end; what holds is that the end does not depend on its sign choices. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_lead_L15_no_tally_below_nought_is_needed_under_the_ends_a_familys_tally_has_equal_headings_A2_among_families_leaves_two_of_one_number_and_B01_with_the_counts_makes_them_one
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFOne.TheEndByDifferences

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint

/-- **1. Two tallies have one number exactly when they have one set of differences.** -/
theorem two_tallies_have_one_number_exactly_when_they_have_one_set_of_differences (n n' : Tally) :
    numT n = numT n' ↔ ∀ w, n w - n (oppU w) = n' w - n' (oppU w) := by
  have hs : ∀ (f : UWay → ℤ), ∑ w, f w = f (true, true, true) + f (true, true, false) + f (true, false, true)
      + f (true, false, false) + f (false, true, true) + f (false, true, false) + f (false, false, true)
      + f (false, false, false) := by
    intro f
    simp [Fintype.sum_prod_type]; ring
  constructor
  · intro h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    simp only [numT, hs, numU, signZ] at hr hx hy hz
    simp at hr hx hy hz
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> simp [oppU] <;> linarith
  · intro h
    have e := fun a b c => h (a, b, c)
    simp only [oppU] at e
    have e1 := e true true true
    have e2 := e true true false
    have e3 := e false true true
    have e4 := e false true false
    simp at e1 e2 e3 e4
    simp only [numT, hs, numU, signZ]
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **2. So the end at a place holds with the differences in place of the number.** -/
theorem so_two_families_whose_tallies_have_one_set_of_differences_are_one_object_by_B01
    {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family)
    (h : ∀ w, tallyOf fam w - tallyOf fam (oppU w) = tallyOf fam' w - tallyOf fam' (oppU w)) :
    obj fam = obj fam' :=
  APFSib.TalliesBelowNought.where_a_familys_records_are_counts_by_tables_the_knock_keeps_and_the_reverse_turns_over_by_B01_two_families_of_one_number_are_one
    obj ρ hB01 hcounts fam fam'
    ((two_tallies_have_one_number_exactly_when_they_have_one_set_of_differences _ _).2 h)

/-- **3. A reading with a scale not nought on each heading gives one reading exactly when the number is one.** -/
theorem a_reading_with_a_scale_not_nought_on_each_heading_is_one_exactly_when_the_number_is
    (c1 c2 : ℤ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (n n' : Tally) :
    (c1 * (numT n).r = c1 * (numT n').r ∧ c1 * (numT n).x = c1 * (numT n').x ∧
      c2 * (numT n).y = c2 * (numT n').y ∧ c2 * (numT n).z = c2 * (numT n').z) ↔ numT n = numT n' := by
  constructor
  · rintro ⟨a, b, c, d⟩
    exact Num4.ext (mul_left_cancel₀ h1 a) (mul_left_cancel₀ h1 b) (mul_left_cancel₀ h2 c)
      (mul_left_cancel₀ h2 d)
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

end APFOne.TheEndByDifferences
