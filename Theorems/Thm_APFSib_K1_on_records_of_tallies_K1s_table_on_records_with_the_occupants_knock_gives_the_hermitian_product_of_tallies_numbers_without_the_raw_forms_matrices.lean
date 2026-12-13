/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1_on_records_of_tallies_K1s_table_on_records_with_the_occupants_knock_gives_the_hermitian_product_of_tallies_numbers_without_the_raw_forms_matrices
title: K1 on records of tallies: K1's table on records, with the occupant's knock, gives the hermitian product of
 tallies' numbers, without the raw form's matrices
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 07:47 ("yes"), to Sib's offer of 07:46. Used as lemmas: from the master,
 row 391 (an entry of K1's table is nought exactly when no costly record has both as parties; at one cost, an
 entry is that cost times the number of records both are party to) and statement 8 of the ends for any number of
 held rings (a knocked tally's number is i times its number, ring by ring); from this packet, the form of a table
 that is one amount on the diagonal, and K1's table on records is the same in either order.
status: PROVED (standard axioms), of any records, costs, listing and tallies. Nothing is derived from the inputs.
 No ruling on records is assumed: each statement says when its conditions hold, not that they do.
statement: in words. A tally is a count of held ways on the occupant's n rings; its number is the master's numN,
 one Gaussian number for each ring. An output is a ring and one of its marks 3 and 7.
 1. The coordinates the outputs read of a tally's number are the real and imaginary parts of its ring's number.
 2. The outputs' coordinates of two tallies' numbers pair to the real part of their hermitian product.
 3. Paired the other way across the two marks, they give its imaginary part.
 4. A knocked tally's number is i times its number, as complex numbers.
 5. The outputs' coordinates of a tally's number and of a knocked tally's number pair to minus the imaginary part.
 6. The tally of two ways on an output's ring has the number twice that output's unit.
 7. Where K1's table on records is c on the diagonal and nought off it, it reads, on two tallies' numbers, c
    times the real part of their hermitian product, and, on the first and the second knocked, minus c times its
    imaginary part. So, with c not nought, the table and the knock give the hermitian product.
 8. K1's table on records reads c times the real part of the hermitian product, on every two tallies, exactly when
    it is c on the diagonal and nought off it.
 9. With every record at one cost above nought, that table is the cost times k on the diagonal and nought off it
    exactly when no record has two different outputs as parties and every output is party to exactly k records.
 10. On a context of at least one ring, no table on records reads any multiple of the imaginary part of the
    hermitian product of tallies' numbers but nought.
 11. (K1 on records of tallies.) Items 8 and 9 at one cost, 7 and 10 together.
note: What it shows. On tallies, the hermitian product of their numbers is K1's table on records and the occupant's
 own knock: the table gives the real part exactly when it meets row 393's condition at any k, and with the knocked
 tally it gives the imaginary part; no table gives the imaginary part alone. Nothing here is read on the raw form:
 a tally's number is numN, its hermitian product is Gaussian-integer arithmetic, and the knock is the master's
 knock on a tally. It does not show: that the records of K1's table are record 153's; that the conditions of items
 8 and 9 hold; anything of numbers that are no tally's, or of K2's readout, which stays read on the raw form
 (record 165). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K1OnRecordsOfTalliesTheComplexNumberOfATallyTheHermitianProductOfTwoTalliesNumbersAndATallyOfTwoWaysReadingTwiceAnOutputsUnit
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFSib.K1OnRecordsOfTallies

open APFPaper5.K1 APFOccupant.AnyRings APFSib.K1OnRecords APFSib.K1sTableOfOwnRecords Complex

variable {n : ℕ}

/-- 1. The coordinates the outputs read of a tally's number are the parts of its ring's number. -/
theorem outCoord_tallyNum (t : WayN n → ℤ) (o : Fin n × Bool) :
    outCoord (tallyNum t) o = if o.2 then (tallyNum t o.1).im else (tallyNum t o.1).re := rfl

/-- The real part of a tally's hermitian product as a sum over the rings. -/
theorem tallyHerm_re (t t' : WayN n → ℤ) :
    ((tallyHerm t t').re : ℝ) =
      ∑ k, ((tallyNum t k).re * (tallyNum t' k).re + (tallyNum t k).im * (tallyNum t' k).im) := by
  rw [GaussianInt.intCast_re, tallyHerm, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, GaussianInt.toComplex_star]
  simp [tallyNum, Complex.mul_re]

/-- The imaginary part of a tally's hermitian product as a sum over the rings. -/
theorem tallyHerm_im (t t' : WayN n → ℤ) :
    ((tallyHerm t t').im : ℝ) =
      ∑ k, ((tallyNum t k).re * (tallyNum t' k).im - (tallyNum t k).im * (tallyNum t' k).re) := by
  rw [GaussianInt.intCast_im, tallyHerm, map_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, GaussianInt.toComplex_star]
  simp [tallyNum, Complex.mul_im]
  ring

/-- 2. The outputs' coordinates of two tallies' numbers pair to the real part of their hermitian product. -/
theorem the_outputs_pair_two_tallies_numbers_to_the_real_part_of_their_hermitian_product (t t' : WayN n → ℤ) :
    ∑ o, outCoord (tallyNum t) o * outCoord (tallyNum t') o = ((tallyHerm t t').re : ℝ) := by
  rw [tallyHerm_re, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [outCoord, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  ring

/-- 3. Paired the other way across the two marks, they give its imaginary part. -/
theorem the_outputs_paired_across_the_marks_give_the_imaginary_part (t t' : WayN n → ℤ) :
    ∑ k, (outCoord (tallyNum t) (k, false) * outCoord (tallyNum t') (k, true) -
      outCoord (tallyNum t) (k, true) * outCoord (tallyNum t') (k, false)) = ((tallyHerm t t').im : ℝ) := by
  rw [tallyHerm_im]
  rfl

/-- 4. A knocked tally's number is `i` times its number, as complex numbers. -/
theorem a_knocked_tallys_number_is_i_times_as_complex_numbers (t : WayN n → ℤ) (k : Fin n) :
    tallyNum (knockedN t) k = I * tallyNum t k := by
  simp only [tallyNum, a_knocked_tallys_number_is_i_times, map_mul]
  congr 1
  rw [GaussianInt.toComplex_def']
  simp

/-- 5. The outputs' coordinates of a tally's number and of a knocked tally's number pair to minus the imaginary
part of their hermitian product. -/
theorem with_the_second_knocked_the_outputs_pair_to_minus_the_imaginary_part (t t' : WayN n → ℤ) :
    ∑ o, outCoord (tallyNum t) o * outCoord (tallyNum (knockedN t')) o = -((tallyHerm t t').im : ℝ) := by
  rw [tallyHerm_im, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [outCoord, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    a_knocked_tallys_number_is_i_times_as_complex_numbers]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The parts of the number of the tally of two ways. -/
theorem numN_twoWays (o : Fin n × Bool) (k : Fin n) :
    numN (twoWays o) k = if k = o.1 then (if o.2 then ⟨0, 2⟩ else ⟨2, 0⟩) else 0 := by
  obtain ⟨j, b⟩ := o
  by_cases hk : k = j
  · subst hk
    cases b <;> simp [numN, twoWays, Fintype.sum_prod_type, APFMark.Inside.signZ]
  · simp [numN, twoWays, hk]

/-- 6. The tally of two ways on an output's ring has the number twice that output's unit. -/
theorem outCoord_twoWays (o x : Fin n × Bool) :
    outCoord (tallyNum (twoWays o)) x = if x = o then 2 else 0 := by
  obtain ⟨j, b⟩ := o
  obtain ⟨k, c⟩ := x
  simp only [outCoord, tallyNum, numN_twoWays]
  by_cases hk : k = j
  · subst hk
    cases b <;> cases c <;> simp [GaussianInt.toComplex_def']
  · simp [hk]

/-- 7. Where K1's table on records is `c` on the diagonal and nought off it, it reads `c` times the real part of
the hermitian product of two tallies' numbers, and, with the second knocked, minus `c` times its imaginary part. -/
theorem where_the_table_is_c_on_the_diagonal_it_and_the_knock_read_the_hermitian_product_of_tallies
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ)
    (h : ∀ o o', atomTable w mark o o' = if o = o' then c else 0) (t t' : WayN n → ℤ) :
    recordForm w mark (tallyNum t) (tallyNum t') = c * ((tallyHerm t t').re : ℝ) ∧
      recordForm w mark (tallyNum t) (tallyNum (knockedN t')) = -(c * ((tallyHerm t t').im : ℝ)) := by
  have hT : atomTable w mark = fun o o' => if o = o' then c else 0 :=
    funext fun o => funext fun o' => h o o'
  refine ⟨?_, ?_⟩
  · rw [recordForm, hT, tableForm_diag, the_outputs_pair_two_tallies_numbers_to_the_real_part_of_their_hermitian_product]
  · rw [recordForm, hT, tableForm_diag, with_the_second_knocked_the_outputs_pair_to_minus_the_imaginary_part]
    ring

/-- A table's form on twice two single coordinates is four times the table's entry. -/
theorem tableForm_two {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (o o' : ι) :
    tableForm G (fun x => if x = o then 2 else 0) (fun y => if y = o' then 2 else 0) = 4 * G o o' := by
  simp [tableForm, ite_mul, mul_ite, Finset.sum_ite_eq']
  ring

/-- 8. K1's table on records reads `c` times the real part of the hermitian product, on every two tallies, exactly
when it is `c` on the diagonal and nought off it. -/
theorem the_table_reads_c_times_the_real_part_on_every_two_tallies_exactly_when_it_is_c_on_the_diagonal_and_nought_off_it
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ) :
    (∀ t t' : WayN n → ℤ, recordForm w mark (tallyNum t) (tallyNum t') = c * ((tallyHerm t t').re : ℝ)) ↔
      ∀ o o', atomTable w mark o o' = if o = o' then c else 0 := by
  constructor
  · intro h o o'
    have h1 := h (twoWays o) (twoWays o')
    have hx : ∀ q : Fin n × Bool, outCoord (tallyNum (twoWays q)) = fun x => if x = q then 2 else 0 :=
      fun q => funext fun x => outCoord_twoWays q x
    rw [← the_outputs_pair_two_tallies_numbers_to_the_real_part_of_their_hermitian_product, recordForm, hx, hx,
      tableForm_two] at h1
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    by_cases hoo : o = o'
    · subst hoo; rw [if_pos rfl]; simp at h1; linarith
    · rw [if_neg hoo]; rw [if_neg (Ne.symm hoo)] at h1; linarith
  · intro h t t'
    exact (where_the_table_is_c_on_the_diagonal_it_and_the_knock_read_the_hermitian_product_of_tallies
      w mark c h t t').1

/-- 9. With every record at one cost above nought, the table is the cost times `k` on the diagonal and nought off
it exactly when no record has two different outputs as parties and every output is party to exactly `k` records. -/
theorem at_one_cost_the_table_is_k_times_the_cost_on_the_diagonal_exactly_when_no_record_has_two_outputs_and_each_has_k
    {W : Type*} [Fintype W] (w : W → ℝ) (eps : ℝ) (heps : 0 < eps) (hw : ∀ a, w a = eps)
    (mark : Fin n × Bool → W → Bool) (k : ℕ) :
    (∀ o o', atomTable w mark o o' = if o = o' then eps * k else 0) ↔
      (∀ a, ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
        ∀ o, (Finset.univ.filter fun a => mark o a = true).card = k := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => by rw [hw a]; exact heps.le
  have hpos : ∀ a, 0 < w a := fun a => by rw [hw a]; exact heps
  have hd : ∀ o, atomTable w mark o o = eps * ((Finset.univ.filter fun a => mark o a = true).card : ℝ) := by
    intro o
    rw [with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
      w eps hw mark o o]
    simp only [and_self]
  constructor
  · intro h
    refine ⟨fun a o o' hne mo mo' => ?_, fun o => ?_⟩
    · have h0 : atomTable w mark o o' = 0 := by rw [h o o', if_neg hne]
      exact (an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties w hw0 mark o o').mp
        h0 a (hpos a) mo mo'
    · have h2 := h o o
      rw [if_pos rfl, hd o] at h2
      exact_mod_cast mul_left_cancel₀ heps.ne' h2
  · rintro ⟨h0, h1⟩ o o'
    by_cases hoo : o = o'
    · subst hoo; rw [if_pos rfl, hd o, h1 o]
    · rw [if_neg hoo]
      exact (an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties w hw0 mark o o').mpr
        fun a _ mo mo' => h0 a o o' hoo mo mo'

/-- 10. On a context of at least one ring, no table on records reads any multiple of the imaginary part of the
hermitian product of tallies' numbers but nought. -/
theorem no_table_on_records_reads_a_multiple_of_the_imaginary_part_on_tallies_but_nought (k0 : Fin n)
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ)
    (h : ∀ t t' : WayN n → ℤ, recordForm w mark (tallyNum t) (tallyNum t') = c * ((tallyHerm t t').im : ℝ)) :
    c = 0 := by
  have h1 := h (twoWays (k0, false)) (twoWays (k0, true))
  have h2 := h (twoWays (k0, true)) (twoWays (k0, false))
  rw [the_record_form_is_the_same_in_either_order w mark (tallyNum (twoWays (k0, false)))] at h1
  rw [← the_outputs_paired_across_the_marks_give_the_imaginary_part] at h1 h2
  simp only [outCoord_twoWays, Prod.mk.injEq] at h1 h2
  simp at h1 h2
  linarith

/-- 11. **K1 on records of tallies.** -/
theorem the_K1_on_records_end_on_tallies (k0 : Fin n) {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Fin n × Bool → W → Bool) :
    (∀ eps : ℝ, 0 < eps → (∀ a, w a = eps) → ∀ k : ℕ,
      ((∀ t t' : WayN n → ℤ,
          recordForm w mark (tallyNum t) (tallyNum t') = eps * k * ((tallyHerm t t').re : ℝ)) ↔
        (∀ a, ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
          ∀ o, (Finset.univ.filter fun a => mark o a = true).card = k)) ∧
    (∀ c : ℝ, (∀ o o', atomTable w mark o o' = if o = o' then c else 0) → ∀ t t' : WayN n → ℤ,
      recordForm w mark (tallyNum t) (tallyNum t') = c * ((tallyHerm t t').re : ℝ) ∧
        recordForm w mark (tallyNum t) (tallyNum (knockedN t')) = -(c * ((tallyHerm t t').im : ℝ))) ∧
    (∀ c : ℝ, (∀ t t' : WayN n → ℤ,
      recordForm w mark (tallyNum t) (tallyNum t') = c * ((tallyHerm t t').im : ℝ)) → c = 0) :=
  ⟨fun eps heps hw k => by
      rw [the_table_reads_c_times_the_real_part_on_every_two_tallies_exactly_when_it_is_c_on_the_diagonal_and_nought_off_it]
      exact at_one_cost_the_table_is_k_times_the_cost_on_the_diagonal_exactly_when_no_record_has_two_outputs_and_each_has_k
        w eps heps hw mark k,
    fun c h => where_the_table_is_c_on_the_diagonal_it_and_the_knock_read_the_hermitian_product_of_tallies w mark c h,
    fun c h => no_table_on_records_reads_a_multiple_of_the_imaginary_part_on_tallies_but_nought k0 w mark c h⟩

end APFSib.K1OnRecordsOfTallies
