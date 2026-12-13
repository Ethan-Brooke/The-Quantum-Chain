/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_on_tallies_the_score_K2_reads_is_the_hermitian_product_of_tallies_that_K1s_table_on_records_and_the_knock_build_in_Sib_399
title: K2 on tallies: the score K2 reads is the hermitian product of tallies that K1's table on records and the knock
 build in Sib 399
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 11:41 ("complete your open items on the list"): the bridge Sib offered in MSG
 sib 412 §2 (the sheet's U8), for Auditor 122's open point, the grounding of the new quadratic reading. Used: this
 packet's tallies definitions (scoreZ, readZ); Sib 399's definitions (tallyHerm), carried in this packet byte for
 byte from Closet f98e77c; the master's a_knocked_tallys_number_is_i_times.
status: PROVED (standard axioms). No definitions.
statement: in words.
 1. A state's reading of an effect is the score of the number against its image under the effect.
 2. On tallies' numbers, the score at the unit is the real part of 399's hermitian product of the two tallies.
 3. With the first tally knocked, the score at the unit is the imaginary part of that product.
 4. the_score_K2_reads_is_the_product_399_builds_from_records collects 1, and 2 with 3: the two scores give the
    whole product.
note: What it shows. 399 shows that K1's table on records, with the occupant's common knock, reads exactly this
 product of tallies' numbers (its trial count: call 8 only). So the restated readout reads, at every effect, the
 product of a number with its image, which is 399's product where both are tallies' numbers. (Not typed here: the
 tallies' numbers are, ring by ring, the multiples of 1 + i, and a map of Gaussian integers keeps them.) It does not
 show that 399's reading is the physical one; that is K1's and the author's. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber
import Definitions.Def_APFSib_K1OnRecordsOfTalliesTheComplexNumberOfATallyTheHermitianProductOfTwoTalliesNumbersAndATallyOfTwoWaysReadingTwiceAnOutputsUnit
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFSib.K2OnTallies

open APFOccupant.AnyRings APFSib.K1OnRecordsOfTallies Matrix

variable {n : ℕ}

/-- A state's reading of an effect is the score of the number against its image under the effect. -/
theorem a_reading_is_the_score_of_a_number_against_its_image (x : Fin n → GaussianInt)
    (E : Matrix (Fin n) (Fin n) GaussianInt) : readZ x E = scoreZ (E *ᵥ x) x 1 := by
  simp [readZ, scoreZ]

theorem star_numN_dot (t t' : WayN n → ℤ) : star (numN t) ⬝ᵥ numN t' = tallyHerm t t' := by
  simp [dotProduct, tallyHerm, Pi.star_apply]

/-- On tallies' numbers, the score at the unit is the real part of Sib 399's hermitian product of tallies. -/
theorem the_score_of_two_tallies_is_the_real_part_of_their_product (t t' : WayN n → ℤ) :
    scoreZ (numN t') (numN t) 1 = (tallyHerm t t').re := by
  simp only [scoreZ, one_mulVec, star_numN_dot]

/-- With the first tally knocked, the score at the unit is the imaginary part of the product. -/
theorem with_one_tally_knocked_the_score_is_the_imaginary_part (t t' : WayN n → ℤ) :
    scoreZ (numN t') (numN (knockedN t)) 1 = (tallyHerm t t').im := by
  have h : star (numN (knockedN t)) ⬝ᵥ numN t' = ⟨0, -1⟩ * tallyHerm t t' := by
    rw [a_knocked_tallys_number_is_i_times, ← star_numN_dot]
    simp only [dotProduct, Pi.star_apply, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : star (⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := by apply Zsqrtd.ext <;> simp
    rw [this]; ring
  simp only [scoreZ, one_mulVec, h]
  simp

/-- **The score K2 reads is the product Sib 399 builds from records.** Every reading is a score of a number against
its image; on tallies' numbers the score at the unit is the real part of 399's product, and with one tally knocked
its imaginary part, so the two scores give the whole product. -/
theorem the_score_K2_reads_is_the_product_399_builds_from_records :
    (∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readZ x E = scoreZ (E *ᵥ x) x 1) ∧
    (∀ t t' : WayN n → ℤ, tallyHerm t t' =
      ⟨scoreZ (numN t') (numN t) 1, scoreZ (numN t') (numN (knockedN t)) 1⟩) := by
  refine ⟨a_reading_is_the_score_of_a_number_against_its_image, fun t t' => ?_⟩
  rw [the_score_of_two_tallies_is_the_real_part_of_their_product,
    with_one_tally_knocked_the_score_is_the_imaginary_part]

end APFSib.K2OnTallies
