/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock
title: K1 on records on n rings: K1's table on records, read through the outputs, is the score exactly when no
 record has two outputs as parties and every output is party to equally many; it never reads the knock's part,
 and with the common knock it gives the hermitian product
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 07:07 ("1"), to Sib's offer of 07:06: K1 on records, the gap left by K1's
 end on n rings (Closet 05cbd6b, teed up at the author's word of 06:58). Used as lemmas, from the master: row
 391 (K1's table is the same in either order; an entry is nought exactly when no costly record has both as
 parties; at one cost, an entry is that cost times the number of records both are party to); the K2 readout on n
 rings (the adjoint of a run's matrix is its walk back); the context of n held rings and its number (numN).
status: PROVED (standard axioms), of any records, costs and listing. Nothing is derived from the inputs. No
 ruling on records (call 16, records 110 to 112, ruling B, B06's one cost) is assumed: each statement says when
 its conditions hold, not that they do.
statement: in words. Numbers are on the occupant's n rings, read on the raw form (record 165). An output is a
 ring and one of its marks 3 and 7. The score is the two-ended score at the unit, the K1 end's score.
 1. The coordinates the outputs read of two numbers pair to their score.
 2. On the outputs' unit numbers the score is one for an output with itself and nought otherwise.
 3. K1's table on records read on two outputs' unit numbers is the table's entry for them.
 4. K1's table on records, read on any two numbers, is the same in either order.
 5. It is c times the score, for every two numbers, exactly when the table is c on the diagonal and nought off it.
 6. With no cost below nought: exactly when no costly record has two different outputs as parties and every
    output scores c with itself.
 7. With every record at one cost above nought: it is that cost times k times the score exactly when no record has
    two different outputs as parties and every output is party to exactly k records.
 8. The run that knocks every ring once has matrix i times the unit.
 9. On a context of at least one ring, no table on records reads any multiple of the reading across the common
    knock but nought.
 10. Where the table reads c times the score, c not nought, the hermitian product of two numbers is the table on
    them, less i times the table on the test and the knocked preparation, all over c.
 11. Where the table reads c times the score, c times the occupant's score of a completed word (prepare by one
    run from ring r, walk another back, read the state at ring r) is the table on the two runs' classes.
 12. The coordinates the outputs read of a tally's number are its counts of marks 3 and 7, each way signed.
 13. (K1 on records on n rings.) Items 7, 4, 9, 10 and 11 together.
note: What it shows. K1's score on the carrier is K1's table on records read through the occupant's outputs,
 marks 3 and 7 of each ring, exactly when that table is one amount on the diagonal and nought off it. At one cost
 that is row 393's condition said of n rings: no record has two outputs as parties, and every output is party to
 equally many, k. The scale is the cost times k. Row 393's unruled sentence, an output is party to no record but
 its own, only makes k one: K1 on records holds at any k, so that sentence is not needed for it. Records read only
 the symmetric part of the hermitian product: the reading across the knock, the i, is read by no table on records
 and comes in with the common knock, a run. Record 153's records are phase-blind, and the score of a test changes
 when the preparation alone takes a phase (on one ring's unit number it is one, and nought once the preparation is
 knocked), so the score is no record of record 153's kind. That is said here by hand and is not typed. It does not
 show: that the records of K1's
 table are record 153's; that the conditions of items 6 and 7 hold (records 110 to 112 and ruling B are where they
 are put); that the score is read on numbers beyond the real span of the outputs other than by K1's own
 bilinearity; K1 for an arbitrary fragment. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K1OnRecordsOnNRingsTheCoordinateEachOutputReadsTheUnitNumberOfAnOutputAndK1sTableOnRecordsReadOnTwoNumbersThroughTheirOutputs
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought
import Theorems.Thm_APFSib_K1s_ruled_table_of_four_outputs_each_with_one_record_of_its_own_at_one_cost_is_nought_across_headings_with_one_number_so_the_hinges_two_assumed_conditions_hold_of_own_records

set_option autoImplicit false

namespace APFSib.K1OnRecords

open APFPaper5.K1 APFSib.K2Readout APFOccupant.RingWords APFOccupant.RingWordsSpread APFOccupant.AnyRings
  APFSib.K1sTableOfOwnRecords Matrix Complex

variable {n : ℕ}

/-- The score at the unit as a sum over the rings. -/
theorem twoEnded_one_eq (e p : Fin n → ℂ) :
    twoEnded p e 1 = ∑ k, ((e k).re * (p k).re + (e k).im * (p k).im) := by
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_re]

/-- 1. The coordinates the outputs read of two numbers pair to their score. -/
theorem the_outputs_coordinates_pair_to_the_score (e p : Fin n → ℂ) :
    ∑ o, outCoord e o * outCoord p o = twoEnded p e 1 := by
  rw [twoEnded_one_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [outCoord, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  ring

/-- An output's coordinate of an output's unit number. -/
theorem outCoord_outUnit (o o' : Fin n × Bool) : outCoord (outUnit o) o' = if o' = o then 1 else 0 := by
  obtain ⟨k, b⟩ := o
  obtain ⟨k', b'⟩ := o'
  by_cases hk : k' = k
  · subst hk
    cases b <;> cases b' <;> simp [outCoord, outUnit]
  · simp [outCoord, outUnit, hk]

/-- 2. On the outputs' unit numbers the score is one for an output with itself and nought otherwise. -/
theorem the_outputs_units_are_orthonormal (o o' : Fin n × Bool) :
    twoEnded (outUnit o') (outUnit o) 1 = if o = o' then 1 else 0 := by
  rw [← the_outputs_coordinates_pair_to_the_score]
  simp only [outCoord_outUnit]
  simp [eq_comm]

/-- A table's form on two single coordinates is the table's entry. -/
theorem tableForm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (o o' : ι) :
    tableForm G (fun x => if x = o then 1 else 0) (fun y => if y = o' then 1 else 0) = G o o' := by
  simp [tableForm, ite_mul, mul_ite, Finset.sum_ite_eq']

/-- The form of a table that is `c` on the diagonal and nought off it. -/
theorem tableForm_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (x y : ι → ℝ) :
    tableForm (fun i j => if i = j then c else 0) x y = c * ∑ i, x i * y i := by
  simp only [tableForm, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- 3. K1's table on records read on two outputs' unit numbers is the table's entry for them. -/
theorem recordForm_outUnit {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool)
    (o o' : Fin n × Bool) : recordForm w mark (outUnit o) (outUnit o') = atomTable w mark o o' := by
  have h1 : ∀ q : Fin n × Bool, outCoord (outUnit q) = fun x => if x = q then 1 else 0 := fun q =>
    funext fun x => outCoord_outUnit q x
  rw [recordForm, h1, h1]
  exact tableForm_single _ o o'

/-- 4. K1's table on records, read on any two numbers, is the same in either order. -/
theorem the_record_form_is_the_same_in_either_order {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Fin n × Bool → W → Bool) (e p : Fin n → ℂ) : recordForm w mark e p = recordForm w mark p e := by
  unfold recordForm tableForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [K1s_table_is_the_same_in_either_order w mark j i]
  ring

/-- 5. The table read through the outputs is `c` times the score exactly when it is `c` on the diagonal and
nought off it. -/
theorem the_record_form_is_c_times_the_score_exactly_when_K1s_table_is_c_on_the_diagonal_and_nought_off_it
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ) :
    (∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) ↔
      ∀ o o', atomTable w mark o o' = if o = o' then c else 0 := by
  constructor
  · intro h o o'
    have h1 := h (outUnit o) (outUnit o')
    rw [recordForm_outUnit, the_outputs_units_are_orthonormal] at h1
    rw [h1]
    split_ifs <;> simp
  · intro h e p
    have hT : atomTable w mark = fun o o' => if o = o' then c else 0 :=
      funext fun o => funext fun o' => h o o'
    rw [recordForm, hT, tableForm_diag, the_outputs_coordinates_pair_to_the_score]

/-- 6. With no cost below nought: exactly when no costly record has two different outputs as parties and every
output scores `c` with itself. -/
theorem with_no_cost_below_nought_the_record_form_is_c_times_the_score_exactly_when_no_costly_record_has_two_outputs
    {W : Type*} [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (mark : Fin n × Bool → W → Bool) (c : ℝ) :
    (∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) ↔
      (∀ a, 0 < w a → ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
        ∀ o, atomTable w mark o o = c := by
  rw [the_record_form_is_c_times_the_score_exactly_when_K1s_table_is_c_on_the_diagonal_and_nought_off_it]
  constructor
  · intro h
    refine ⟨fun a ha o o' hne mo mo' => ?_, fun o => by rw [h o o, if_pos rfl]⟩
    have h0 : atomTable w mark o o' = 0 := by rw [h o o', if_neg hne]
    exact (an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties w hw mark o o').mp
      h0 a ha mo mo'
  · rintro ⟨h0, hd⟩ o o'
    by_cases hoo : o = o'
    · subst hoo; rw [if_pos rfl, hd]
    · rw [if_neg hoo]
      exact (an_entry_of_K1s_table_is_nought_exactly_when_no_costly_record_has_both_as_parties w hw mark o o').mpr
        fun a ha mo mo' => h0 a ha o o' hoo mo mo'

/-- 7. With every record at one cost above nought: the table is that cost times `k` times the score exactly when
no record has two different outputs as parties and every output is party to exactly `k` records. -/
theorem at_one_cost_the_record_form_is_k_times_the_cost_times_the_score_exactly_when_no_record_has_two_outputs_and_each_has_k
    {W : Type*} [Fintype W] (w : W → ℝ) (eps : ℝ) (heps : 0 < eps) (hw : ∀ a, w a = eps)
    (mark : Fin n × Bool → W → Bool) (k : ℕ) :
    (∀ e p : Fin n → ℂ, recordForm w mark e p = eps * k * twoEnded p e 1) ↔
      (∀ a, ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
        ∀ o, (Finset.univ.filter fun a => mark o a = true).card = k := by
  rw [with_no_cost_below_nought_the_record_form_is_c_times_the_score_exactly_when_no_costly_record_has_two_outputs
    w (fun a => by rw [hw a]; exact heps.le) mark (eps * k)]
  have hd : ∀ o, atomTable w mark o o = eps * ((Finset.univ.filter fun a => mark o a = true).card : ℝ) := by
    intro o
    rw [with_every_record_at_one_cost_two_outputs_score_that_cost_times_the_number_of_records_both_are_party_to
      w eps hw mark o o]
    simp only [and_self]
  have hpos : ∀ a, 0 < w a := fun a => by rw [hw a]; exact heps
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun a o o' hne mo mo' => h0 a (hpos a) o o' hne mo mo', fun o => ?_⟩
    have h2 := h1 o
    rw [hd o] at h2
    exact_mod_cast mul_left_cancel₀ heps.ne' h2
  · rintro ⟨h0, h1⟩
    exact ⟨fun a _ o o' hne mo mo' => h0 a o o' hne mo mo', fun o => by rw [hd o, h1 o]⟩

/-- A run of ring knocks is the diagonal of `i` to the number of times each ring is knocked. -/
theorem ract_knocks (l : List (Fin n)) :
    ract (l.map RMove.knock) = diagonal fun a => I ^ l.count a := by
  induction l with
  | nil => simp [ract]
  | cons k l ih =>
    simp only [List.map_cons, ract, rmat, ih, D, diagonal_mul_diagonal, List.count_cons]
    congr 1; funext a
    by_cases h : a = k
    · subst h; simp [pow_succ, mul_comm]
    · simp [h, Ne.symm h]

/-- 8. The run that knocks every ring once has matrix `i` times the unit. -/
theorem the_common_knocks_matrix_is_i (n : ℕ) :
    ract ((List.finRange n).map RMove.knock) = I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [ract_knocks, smul_one_eq_diagonal]
  congr 1; funext a
  rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange a), pow_one]

/-- The score across the common knock as a sum over the rings. -/
theorem twoEnded_knock_eq (e p : Fin n → ℂ) :
    twoEnded p e (ract ((List.finRange n).map RMove.knock)) =
      ∑ k, ((e k).im * (p k).re - (e k).re * (p k).im) := by
  rw [the_common_knocks_matrix_is_i]
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, smul_mulVec, one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- 9. On a context of at least one ring, no table on records reads any multiple of the reading across the common
knock but nought. -/
theorem no_table_on_records_reads_a_multiple_of_the_reading_across_the_common_knock_but_nought (k0 : Fin n)
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ)
    (h : ∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e (ract ((List.finRange n).map RMove.knock))) :
    c = 0 := by
  have h1 := h (outUnit (k0, false)) (outUnit (k0, true))
  have h2 := h (outUnit (k0, true)) (outUnit (k0, false))
  rw [the_record_form_is_the_same_in_either_order w mark (outUnit (k0, false))] at h1
  rw [twoEnded_knock_eq] at h1 h2
  simp [outUnit, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im] at h1 h2
  linarith

/-- 10. Where the table reads `c` times the score, `c` not nought, the hermitian product of two numbers is the
table on them, less `i` times the table on the test and the knocked preparation, all over `c`. -/
theorem records_and_the_common_knock_read_the_hermitian_product {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Fin n × Bool → W → Bool) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) (e p : Fin n → ℂ) :
    star e ⬝ᵥ p = ((recordForm w mark e p : ℂ) -
      I * recordForm w mark e (ract ((List.finRange n).map RMove.knock) *ᵥ p)) / c := by
  have H : star e ⬝ᵥ p = (twoEnded p e 1 : ℂ) -
      I * twoEnded (ract ((List.finRange n).map RMove.knock) *ᵥ p) e 1 := by
    rw [the_common_knocks_matrix_is_i]
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [h, h, H]
  push_cast
  field_simp

/-- 11. Where the table reads `c` times the score, `c` times the occupant's score of a completed word is the
table on the two runs' classes. -/
theorem the_occupants_score_of_a_completed_word_is_read_by_K1s_table_on_records {W : Type*} [Fintype W]
    (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ)
    (h : ∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) (r : Fin n) (v u : List (RMove n)) :
    c * state (Pi.single r 1) (ract (rwalkBack v) * ract u) =
      recordForm w mark (ract v *ᵥ Pi.single r 1) (ract u *ᵥ Pi.single r 1) := by
  rw [h]
  congr 1
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec]
  rw [← the_adjoint_of_a_runs_matrix_is_its_walk_back, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- 12. The coordinates the outputs read of a tally's number are its counts of marks 3 and 7, each way signed. -/
theorem the_outputs_of_a_tallys_number_read_its_signed_counts_of_marks_3_and_7 (t : WayN n → ℤ) (k : Fin n)
    (m : Bool) :
    outCoord (fun j => (numN t j : ℂ)) (k, m) =
      ∑ ab : Bool × Bool, (t (k, ab) : ℝ) * (APFMark.Inside.signZ (if m then ab.2 else ab.1) : ℝ) := by
  cases m
  · simp only [outCoord, Bool.false_eq_true, if_false]
    rw [← GaussianInt.intCast_re]
    simp [numN, Fintype.sum_prod_type]
  · simp only [outCoord, if_true]
    rw [← GaussianInt.intCast_im]
    simp [numN, Fintype.sum_prod_type]

/-- 13. **K1 on records on n rings.** -/
theorem the_K1_on_records_end_on_n_rings (k0 : Fin n) {W : Type*} [Fintype W] (w : W → ℝ)
    (mark : Fin n × Bool → W → Bool) :
    (∀ eps : ℝ, 0 < eps → (∀ a, w a = eps) → ∀ k : ℕ,
      ((∀ e p : Fin n → ℂ, recordForm w mark e p = eps * k * twoEnded p e 1) ↔
        (∀ a, ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False) ∧
          ∀ o, (Finset.univ.filter fun a => mark o a = true).card = k)) ∧
    (∀ e p : Fin n → ℂ, recordForm w mark e p = recordForm w mark p e) ∧
    (∀ c : ℝ, (∀ e p : Fin n → ℂ,
      recordForm w mark e p = c * twoEnded p e (ract ((List.finRange n).map RMove.knock))) → c = 0) ∧
    (∀ c : ℝ, c ≠ 0 → (∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) →
      ∀ e p : Fin n → ℂ, star e ⬝ᵥ p = ((recordForm w mark e p : ℂ) -
        I * recordForm w mark e (ract ((List.finRange n).map RMove.knock) *ᵥ p)) / c) ∧
    (∀ c : ℝ, (∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) →
      ∀ (r : Fin n) (v u : List (RMove n)), c * state (Pi.single r 1) (ract (rwalkBack v) * ract u) =
        recordForm w mark (ract v *ᵥ Pi.single r 1) (ract u *ᵥ Pi.single r 1)) :=
  ⟨fun eps heps hw k =>
      at_one_cost_the_record_form_is_k_times_the_cost_times_the_score_exactly_when_no_record_has_two_outputs_and_each_has_k
        w eps heps hw mark k,
    the_record_form_is_the_same_in_either_order w mark,
    fun c h => no_table_on_records_reads_a_multiple_of_the_reading_across_the_common_knock_but_nought k0 w mark c h,
    fun c hc h => records_and_the_common_knock_read_the_hermitian_product w mark c hc h,
    fun c h => the_occupants_score_of_a_completed_word_is_read_by_K1s_table_on_records w mark c h⟩

end APFSib.K1OnRecords
