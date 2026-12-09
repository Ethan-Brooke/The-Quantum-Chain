/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 300, 2026-11-29; not gated, not reviewed)
name: APFOne_one_weak_reading_of_strength_at_least_a_third_splits_every_rank_one_POVM_exactly_into_a_POVM_on_each_outcome
title: One weak reading of strength at least a third splits every rank-one POVM exactly into a POVM on each
 outcome
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". This seat's NOTE of 19:26 (M3, the core, proved on paper), sections 2 and 3, and its NOTE of 19:04
 (the exact split). Sib's coordination NOTE (15:55), piece M3. Sib's steering Def (M2, the two-by-two matrices). This pass's Def.
status: Theorems of two-by-two matrix algebra over the Def. Nothing is derived from the inputs.
statement: in words.
 1. (pauli_mul_self, pauli_neg, pauli_ct, halfProj_ct, halfProj_mul_self, halfProj_mul_neg, halfProj_neg_mul,
    weakPlus_ct) The Pauli matrix of a vector squares to its length squared; for a unit vector the two halves are
    complementary projections; the weak map is Hermitian.
 2. (weakPlus_sq) For p in [0, 1] and a unit vector a, the weak map's square is one half of one plus (2p - 1) times
    pauli a.
 3. (pauli_sum, pauli_smul, sum_smul_blochEff) A weighted sum of Bloch effects is the sum of the weights times one
    plus the Pauli matrix of the weighted sum of their vectors.
 4. (exact_split_bloch) In real coordinates: for unit vectors r i and weights α i summing to one whose weighted sum
    of vectors is nought, and any c in [0, 1/6], there are a unit vector a and numbers t i in [0, 1] with the sum
    of t i α i one half and the sum of t i α i r i equal to -c a. The weights need not be signed.
 5. (exact_split_matrix) So for p in [1/3, 1/2]: the sum of t i times the Bloch effects is the weak map's square
    along a, and the sum of 1 - t i times them is the other outcome's. Every rank-one POVM is one weak reading of
    strength p followed, on each outcome, by a POVM.
note: This is the exact split of the 19:04 NOTE, typed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWeakReadingOfStrengthPAlongAnAxisThePauliMatrixOfAVectorBlochEffectsTheTwoByTwoDeterminantAndDephasing

set_option autoImplicit false

open APFSib.Steering
open scoped Matrix ComplexConjugate

namespace APFOne.WeakSplit

theorem pauli_mul_self (a : Fin 3 → ℝ) : pauli a * pauli a = ((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, pow_two] <;>
    first | (constructor <;> ring) | ring

theorem pauli_neg (a : Fin 3 → ℝ) : pauli (-a) = -pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

theorem pauli_ct (a : Fin 3 → ℝ) : (pauli a)ᴴ = pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply, Complex.ext_iff] 

theorem halfProj_ct (a : Fin 3 → ℝ) : (halfProj a)ᴴ = halfProj a := by
  simp only [halfProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, pauli_ct]
  congr 1; simp

theorem halfProj_mul_self (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    halfProj a * halfProj a = halfProj a := by
  have h := pauli_mul_self a
  rw [ha] at h
  simp only [halfProj, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h, Complex.ofReal_one, one_smul]
  rw [show (1 + pauli a + (pauli a + 1)) = (2 : ℂ) • (1 + pauli a) by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem halfProj_mul_neg (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    halfProj a * halfProj (-a) = 0 := by
  have h := pauli_mul_self a
  rw [ha] at h
  simp only [halfProj, pauli_neg, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_neg, h,
    Complex.ofReal_one, one_smul]
  rw [show (1 + pauli a + -(pauli a + 1) : M2) = 0 by abel, smul_zero]

theorem halfProj_neg_mul (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    halfProj (-a) * halfProj a = 0 := by
  have h := pauli_mul_self a
  rw [ha] at h
  simp only [halfProj, pauli_neg, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, neg_mul, h,
    Complex.ofReal_one, one_smul]
  rw [show (1 + -pauli a + (pauli a + -1) : M2) = 0 by abel, smul_zero]

theorem weakPlus_ct (p : ℝ) (a : Fin 3 → ℝ) : (weakPlus p a)ᴴ = weakPlus p a := by
  simp only [weakPlus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, halfProj_ct, Complex.star_def,
    Complex.conj_ofReal]

/-- The weak reading's map squared: one half of one plus (2p - 1) times the turn's matrix along a. -/
theorem weakPlus_sq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    (weakPlus p a)ᴴ * weakPlus p a = (1 / 2 : ℂ) • (1 + ((2 * p - 1 : ℝ) : ℂ) • pauli a) := by
  have ha' : (-a) 0 ^ 2 + (-a) 1 ^ 2 + (-a) 2 ^ 2 = 1 := by simp [ha]
  rw [weakPlus_ct]
  simp only [weakPlus, add_mul, mul_add, smul_mul_smul_comm, halfProj_mul_self a ha, halfProj_mul_self (-a) ha',
    halfProj_mul_neg a ha, halfProj_neg_mul a ha, smul_zero, add_zero, zero_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0, Real.mul_self_sqrt (by linarith)]
  simp only [halfProj, pauli_neg, smul_smul, smul_add, smul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> ring

theorem pauli_sum {k : ℕ} (f : Fin k → Fin 3 → ℝ) : pauli (fun j => ∑ i, f i j) = ∑ i, pauli (f i) := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp [pauli, Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.sum_neg_distrib]

theorem pauli_smul (x : ℝ) (v : Fin 3 → ℝ) : pauli (fun j => x * v j) = (x : ℂ) • pauli v := by
  ext m n
  fin_cases m <;> fin_cases n <;> simp [pauli] <;> ring

/-- A weighted sum of Bloch effects is a multiple of one plus the turn's matrix of the weighted sum of their
vectors. -/
theorem sum_smul_blochEff {k : ℕ} (x α : Fin k → ℝ) (r : Fin k → Fin 3 → ℝ) :
    ∑ i, (x i : ℂ) • blochEff (α i) (r i) =
      ((∑ i, x i * α i : ℝ) : ℂ) • 1 + pauli (fun j => ∑ i, x i * α i * r i j) := by
  rw [pauli_sum]
  simp only [blochEff, smul_add, smul_smul, Finset.sum_add_distrib, Complex.ofReal_sum, ← Finset.sum_smul]
  congr 1
  · congr 1; congr 1; ext i; push_cast; ring
  · congr 1; ext i
    rw [show (fun j => x i * α i * r i j) = (fun j => (x i * α i) * r i j) from rfl, pauli_smul]
    push_cast; ring_nf

/-- The exact split in real coordinates. -/
theorem exact_split_bloch {k : ℕ} (α : Fin k → ℝ) (r : Fin k → Fin 3 → ℝ) (c : ℝ)
    (hr : ∀ i, ∑ j, r i j ^ 2 = 1) (h1 : ∑ i, α i = 1) (h0 : ∀ j, ∑ i, α i * r i j = 0)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 6) :
    ∃ (a : Fin 3 → ℝ) (t : Fin k → ℝ), ∑ j, a j ^ 2 = 1 ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∑ i, t i * α i = 1 / 2 ∧
      ∀ j, ∑ i, t i * α i * r i j = -c * a j := by
  -- a coordinate axis carrying a third of the weight
  set M : Fin 3 → ℝ := fun j => ∑ i, α i * r i j ^ 2 with hM
  have hsum : ∑ j, M j = 1 := by
    simp only [hM]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hr, mul_one, h1]
  obtain ⟨k0, -, hk0⟩ : ∃ k0 ∈ Finset.univ, (fun _ => (1 / 3 : ℝ)) k0 ≤ M k0 := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    simp [hsum]
  set u : Fin 3 → ℝ := fun j => ∑ i, α i * r i j * r i k0 with hu
  set nu : ℝ := Real.sqrt (∑ j, u j ^ 2) with hnu
  have huk : u k0 = M k0 := by simp only [hu, hM]; congr 1; ext i; ring
  have hnu_ge : M k0 ≤ nu := by
    rw [← huk, hnu]
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k0)
  have hnu_pos : 0 < nu := by linarith
  have hrb : ∀ i, |r i k0| ≤ 1 := by
    intro i
    have : r i k0 ^ 2 ≤ 1 := by
      rw [← hr i]
      exact Finset.single_le_sum (f := fun j => r i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k0)
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hcn : c / nu ≤ 1 / 2 := by
    rw [div_le_iff₀ hnu_pos]; linarith
  refine ⟨fun j => -(u j / nu), fun i => 1 / 2 + c / nu * r i k0, ?_, ?_, ?_, ?_⟩
  · have : ∑ j, u j ^ 2 = nu ^ 2 := by rw [hnu, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    have e : ∀ j, (-(u j / nu)) ^ 2 = u j ^ 2 * (nu ^ 2)⁻¹ := fun j => by ring
    simp only [e]
    rw [← Finset.sum_mul, this]
    field_simp
  · intro i
    have h := abs_le.mp (hrb i)
    have hcn0 : 0 ≤ c / nu := div_nonneg hc0 hnu_pos.le
    constructor <;> nlinarith [h.1, h.2]
  · simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    have : ∑ i, c / nu * r i k0 * α i = c / nu * ∑ i, α i * r i k0 := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [this, h0 k0]; ring
  · intro j
    simp only [add_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, 1 / 2 * α i * r i j = 1 / 2 * ∑ i, α i * r i j := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    have e2 : ∑ i, c / nu * r i k0 * α i * r i j = c / nu * u j := by
      simp only [hu]; rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [e1, e2, h0 j]
    field_simp
    ring


/-- The exact split as matrices: for p in [1/3, 1/2], every rank-one POVM is one weak reading of strength p followed,
on each outcome, by a POVM. -/
theorem exact_split_matrix {k : ℕ} (α : Fin k → ℝ) (r : Fin k → Fin 3 → ℝ) (p : ℝ) (hp : 1 / 3 ≤ p)
    (hp2 : p ≤ 1 / 2) (hr : ∀ i, r i 0 ^ 2 + r i 1 ^ 2 + r i 2 ^ 2 = 1) (h1 : ∑ i, α i = 1)
    (h0 : ∀ j, ∑ i, α i * r i j = 0) :
    ∃ (a : Fin 3 → ℝ) (t : Fin k → ℝ), a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∑ i, (t i : ℂ) • blochEff (α i) (r i) = (weakPlus p a)ᴴ * weakPlus p a ∧
      ∑ i, ((1 - t i : ℝ) : ℂ) • blochEff (α i) (r i) = (weakPlus p (-a))ᴴ * weakPlus p (-a) := by
  obtain ⟨a, t, ha, ht, hta, htr⟩ := exact_split_bloch α r ((1 - 2 * p) / 2)
    (fun i => by rw [Fin.sum_univ_three]; exact hr i) h1 h0 (by linarith) (by linarith)
  have ha3 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by rw [← Fin.sum_univ_three (f := fun j => a j ^ 2)]; exact ha
  have hna3 : (-a) 0 ^ 2 + (-a) 1 ^ 2 + (-a) 2 ^ 2 = 1 := by simp [ha3]
  refine ⟨a, t, ha3, ht, ?_, ?_⟩
  · rw [sum_smul_blochEff, weakPlus_sq p (by linarith) (by linarith) a ha3, hta]
    have : (fun j => ∑ i, t i * α i * r i j) = fun j => ((2 * p - 1) / 2) * a j := by
      ext j; rw [htr j]; ring
    rw [this, pauli_smul]
    simp only [smul_add, smul_smul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  · rw [sum_smul_blochEff, weakPlus_sq p (by linarith) (by linarith) (-a) hna3]
    have e1 : ∑ i, (1 - t i) * α i = 1 / 2 := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h1, hta]; norm_num
    have e2 : (fun j => ∑ i, (1 - t i) * α i * r i j) = fun j => (-(2 * p - 1) / 2) * a j := by
      ext j
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h0 j, htr j]
      ring
    rw [e1, e2, pauli_smul, pauli_neg]
    simp only [smul_add, smul_smul, smul_neg, ← neg_smul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring

end APFOne.WeakSplit
