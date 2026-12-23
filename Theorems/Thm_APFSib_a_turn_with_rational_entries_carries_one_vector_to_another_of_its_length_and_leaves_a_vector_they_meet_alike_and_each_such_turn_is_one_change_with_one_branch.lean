/-
name: APFSib_a_turn_with_rational_entries_carries_one_vector_to_another_of_its_length_and_leaves_a_vector_they_meet_alike_and_each_such_turn_is_one_change_with_one_branch
title: A turn with rational entries carries one vector to another of its length and leaves a vector they meet alike, and each such turn is one change with one branch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. carried_across: for vectors a and b with rational entries, of one length, with the same product against v, there is a unitary matrix with rational entries that takes
    a to b and leaves v as it was. It is the relative form of Witt's lemma, in this case.
 2. a_rational_turn_is_a_change: every unitary matrix with rational entries is one change of the fragment, of one branch.
note: Equal length and the same complex product are both needed; equal shares alone do not give them. One branch says that no record of a branch is kept, and not that the
 runs cost nothing (Auditor 292). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem star_dot (x y : Fin n → ℂ) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by rw [star_dotProduct, star_star, dotProduct_comm]

/-- **26. One vector carried to another, the state left alone.** -/
theorem carried_across (a b v : Fin n → ℂ) (long : star a ⬝ᵥ a = star b ⬝ᵥ b) (alike : star a ⬝ᵥ v = star b ⬝ᵥ v)
    (ra : ∀ i, a i ∈ ratParts) (rb : ∀ i, b i ∈ ratParts) :
    ∃ Un : Matrix (Fin n) (Fin n) ℂ, Unᴴ * Un = 1 ∧ Un *ᵥ a = b ∧ Un *ᵥ v = v ∧ Rational Un := by
  classical
  by_cases ab : a = b
  · exact ⟨1, by simp, by simp [ab], by simp, Rational.one⟩
  let d : Fin n → ℂ := a - b
  have d0 : star d ⬝ᵥ d ≠ 0 := fun h => ab (sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 h))
  let z : ℂ := star d ⬝ᵥ a
  have zz : z + star z = star d ⬝ᵥ d := by
    have : star z = star a ⬝ᵥ d := star_dot d a
    rw [this]
    simp only [z, d, star_sub, sub_dotProduct, dotProduct_sub]
    rw [long]; ring
  have z0 : z ≠ 0 := fun h => d0 (by rw [← zz, h]; simp)
  have sz0 : star z ≠ 0 := star_ne_zero.2 z0
  have dv : star d ⬝ᵥ v = 0 := by simp only [d, star_sub, sub_dotProduct, alike, sub_self]
  refine ⟨1 - z⁻¹ • vecMulVec d (star d), ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, sub_mul, one_mul, mul_sub, mul_one,
      smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, ← zz]
    have : (star z)⁻¹ * z⁻¹ * (z + star z) = (star z)⁻¹ + z⁻¹ := by field_simp
    rw [this, add_smul]; abel
  · rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    rw [show z⁻¹ * (star d ⬝ᵥ a) = 1 from inv_mul_cancel₀ z0, one_smul]
    simp [d]
  · rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dv]; simp
  · have rd : ∀ i, d i ∈ ratParts := fun i => ratParts.sub_mem (ra i) (rb i)
    have rz : z ∈ ratParts := Subring.sum_mem _ fun i _ => ratParts.mul_mem (star_rat (rd i)) (ra i)
    have rzi : z⁻¹ ∈ ratParts := by
      obtain ⟨p, q, hp, hq⟩ := rz
      refine ⟨p / (p * p + q * q), -q / (p * p + q * q), ?_, ?_⟩
      · rw [Complex.inv_re, Complex.normSq_apply, hp, hq]; push_cast; rfl
      · rw [Complex.inv_im, Complex.normSq_apply, hp, hq]; push_cast; rfl
    exact Rational.one.sub (Rational.times (fun i j => by rw [vecMulVec_apply]; exact ratParts.mul_mem (rd i) (star_rat (rd j))) rzi)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- Every rational unitary is a change of the fragment, exactly: one branch, with no record kept. -/
theorem a_rational_turn_is_a_change (Un : Matrix (Fin n) (Fin n) ℂ) (hU : Unᴴ * Un = 1) (hr : Rational Un) :
    ∃ p : Change eps T, p.E.length = 1 ∧ actOf p.N p.L p.E = conjBy Un := by
  obtain ⟨D, hD, g, hg⟩ := a_common_scale (fun x : Fin n × Fin n => Un x.1 x.2) fun x => hr x.1 x.2
  obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys (of fun i j => g (i, j))
  have num : runNum S = ((2 * D : ℕ) : ℂ) • Un := by
    rw [hS, two_smul ℤ]; ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hg]; push_cast; ring
  have D0 : ((2 * D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * D ≠ 0 by omega)
  have h2 : 1 ≤ 2 * D := by omega
  have b : backOf 1 (2 * D) [S] = 1 := by
    rw [backOf_squares]; simp only [squares, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [num, conjTranspose_smul, smul_mul_smul_comm, hU, smul_smul, Complex.star_def, Complex.conj_natCast, sq, inv_mul_cancel₀ (mul_ne_zero D0 D0), one_smul]
  refine ⟨⟨1, 2 * D, [S], le_rfl, h2, (the_bills_say eps heps T hT 1 (2 * D) le_rfl h2 [S]).2.2 b⟩, rfl, LinearMap.ext fun X => ?_⟩
  show actOf 1 (2 * D) [S] X = conjBy Un X
  rw [actOf_apply, conjBy_apply]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [num, conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_natCast]
  have : ((1 / (((1 : ℕ) : ℝ) * ((2 * D : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) * (((2 * D : ℕ) : ℂ) * ((2 * D : ℕ) : ℂ)) = 1 := by
    push_cast; have : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    field_simp
  rw [this, one_smul]

end APFSib.ClosingOnTheOccupant
