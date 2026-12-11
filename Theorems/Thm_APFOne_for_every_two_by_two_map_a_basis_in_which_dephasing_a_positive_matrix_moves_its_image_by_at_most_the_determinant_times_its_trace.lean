/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 300, 2026-11-29; not gated, not reviewed)
name: APFOne_for_every_two_by_two_map_a_basis_in_which_dephasing_a_positive_matrix_moves_its_image_by_at_most_the_determinant_times_its_trace
title: For every two-by-two map, a basis in which dephasing a positive matrix moves its image by at most the
 determinant times its trace
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". This seat's NOTE of 19:26 (M3, the core, proved on paper), sections 2 and 3, and its NOTE of 19:04
 (the exact split). Sib's coordination NOTE (15:55), piece M3. Sib's steering Def (M2, the two-by-two matrices). This pass's Def.
status: Theorems of two-by-two matrix algebra over the Def. Nothing is derived from the inputs.
statement: in words.
 1. (lagrange, entry_prod_le) Lagrange's identity for two rows; with orthogonal rows, each entry of one row times
    each entry of the other is at most |det|.
 2. (form_two, offdiag_sq_le, norm_offdiag_le) A positive two-by-two matrix has its off-diagonal entry's square at
    most the product of its diagonal, and its norm at most half its trace.
 3. (leaf_entry_le) With orthogonal rows, Bᴴ (G - dephase G) B has every entry at most |det B| times the trace of G.
 4. (root_eq, V_orth, orth_eq, singular_basis) For every two-by-two K there is a unitary Q with the rows of Qᴴ K
    orthogonal: the eigenbasis of K Kᴴ, written out.
 5. (det2_mul, norm_det2_unitary, conj_form, conj_pos, conj_identity, trace_conj) The determinant multiplies; a
    unitary's has norm one; conjugation keeps positivity and the trace.
 6. (leaf_bound) For every K there is a unitary Q such that, for every positive G, dephasing G in Q's basis moves
    each entry of Kᴴ G K by at most |det K| times the trace of G.
 7. (dephase_sum) Dephasings in one basis of G's summing to one sum to one.
note: This is the leaf bound of the 19:26 NOTE, steps 4 and 5, typed. The rounded leaf is a reading in Q's basis
 followed by a choice of label. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWeakReadingOfStrengthPAlongAnAxisThePauliMatrixOfAVectorBlochEffectsTheTwoByTwoDeterminantAndDephasing

set_option autoImplicit false

open APFSib.Steering
open scoped Matrix ComplexConjugate

namespace APFOne.WeakSplit

/-- Lagrange's identity for two rows of a two-by-two matrix. -/
theorem lagrange (B : M2) :
    Complex.normSq (det2 B) =
      (Complex.normSq (B 0 0) + Complex.normSq (B 0 1)) * (Complex.normSq (B 1 0) + Complex.normSq (B 1 1)) -
        Complex.normSq (B 0 0 * conj (B 1 0) + B 0 1 * conj (B 1 1)) := by
  simp only [det2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

/-- With orthogonal rows, each product of an entry of one row and an entry of the other is at most |det|. -/
theorem entry_prod_le (B : M2) (horth : B 0 0 * conj (B 1 0) + B 0 1 * conj (B 1 1) = 0) (m n : Fin 2) :
    ‖B 0 m‖ * ‖B 1 n‖ ≤ ‖det2 B‖ := by
  have hl := lagrange B
  rw [horth, map_zero, sub_zero] at hl
  have h0 : Complex.normSq (B 0 m) ≤ Complex.normSq (B 0 0) + Complex.normSq (B 0 1) := by
    fin_cases m <;> simp [Complex.normSq_nonneg]
  have h1 : Complex.normSq (B 1 n) ≤ Complex.normSq (B 1 0) + Complex.normSq (B 1 1) := by
    fin_cases n <;> simp [Complex.normSq_nonneg]
  have hsq : (‖B 0 m‖ * ‖B 1 n‖) ^ 2 ≤ ‖det2 B‖ ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hl]
    exact mul_le_mul h0 h1 (Complex.normSq_nonneg _) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).mp hsq

theorem form_two (G : M2) (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * G i j * v j) =
      star (v 0) * G 0 0 * v 0 + star (v 0) * G 0 1 * v 1 + star (v 1) * G 1 0 * v 0 + star (v 1) * G 1 1 * v 1 := by
  simp [Fin.sum_univ_two]; ring

/-- A positive two-by-two matrix: its off-diagonal entry's square is at most the product of its diagonal. -/
theorem offdiag_sq_le (G : M2) (hH : Gᴴ = G) (hP : ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * G i j * v j).re) :
    0 ≤ (G 0 0).re ∧ 0 ≤ (G 1 1).re ∧ Complex.normSq (G 0 1) ≤ (G 0 0).re * (G 1 1).re := by
  have h10 : G 1 0 = conj (G 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simp [Matrix.conjTranspose_apply] at this
    rw [← this]
  have e0 := hP ![1, 0]
  have e1 := hP ![0, 1]
  simp only [form_two] at e0 e1
  simp at e0 e1
  refine ⟨e0, e1, ?_⟩
  rcases lt_or_eq_of_le e0 with hpos | hzero
  · have q := hP ![-(G 0 1), ((G 0 0).re : ℂ)]
    simp only [form_two, h10] at q
    simp at q
    simp only [Complex.normSq_apply]
    nlinarith [q]
  · -- the diagonal entry is nought, so the off-diagonal one is too
    have hq : ∀ s : ℝ, 0 ≤ (G 1 1).re - 2 * s * Complex.normSq (G 0 1) := by
      intro s
      have q := hP ![-(G 0 1) * (s : ℂ), 1]
      simp only [form_two, h10] at q
      simp [← hzero] at q
      simp only [Complex.normSq_apply]
      nlinarith [q]
    rw [← hzero, zero_mul]
    by_contra hc
    have hc' : 0 < Complex.normSq (G 0 1) := lt_of_not_ge hc
    have h := hq (((G 1 1).re + 1) / Complex.normSq (G 0 1))
    rw [mul_assoc, div_mul_cancel₀ _ hc'.ne'] at h
    linarith

theorem norm_offdiag_le (G : M2) (hH : Gᴴ = G) (hP : ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * G i j * v j).re) :
    ‖G 0 1‖ ≤ ((G 0 0).re + (G 1 1).re) / 2 := by
  obtain ⟨h0, h1, h⟩ := offdiag_sq_le G hH hP
  have hs : ‖G 0 1‖ ^ 2 ≤ (((G 0 0).re + (G 1 1).re) / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg ((G 0 0).re - (G 1 1).re)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).mp hs

/-- The leaf bound: with orthogonal rows, B sends the dephasing error of a positive matrix to entries no larger than
|det B| times its trace. -/
theorem leaf_entry_le (B G : M2) (horth : B 0 0 * conj (B 1 0) + B 0 1 * conj (B 1 1) = 0) (hH : Gᴴ = G)
    (hP : ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * G i j * v j).re) (m n : Fin 2) :
    ‖(Bᴴ * (G - dephase G) * B) m n‖ ≤ ‖det2 B‖ * ((G 0 0).re + (G 1 1).re) := by
  have h10 : G 1 0 = conj (G 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simp [Matrix.conjTranspose_apply] at this
    rw [← this]
  have hent : (Bᴴ * (G - dephase G) * B) m n =
      conj (B 0 m) * G 0 1 * B 1 n + conj (B 1 m) * G 1 0 * B 0 n := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, dephase, Matrix.conjTranspose_apply]
    ring
  rw [hent]
  have hg := norm_offdiag_le G hH hP
  have hg0 : 0 ≤ ((G 0 0).re + (G 1 1).re) / 2 := le_trans (norm_nonneg _) hg
  have p1 := entry_prod_le B horth m n
  have p2 := entry_prod_le B horth n m
  calc ‖conj (B 0 m) * G 0 1 * B 1 n + conj (B 1 m) * G 1 0 * B 0 n‖
      ≤ ‖conj (B 0 m) * G 0 1 * B 1 n‖ + ‖conj (B 1 m) * G 1 0 * B 0 n‖ := norm_add_le _ _
    _ = ‖G 0 1‖ * (‖B 0 m‖ * ‖B 1 n‖) + ‖G 0 1‖ * (‖B 0 n‖ * ‖B 1 m‖) := by
        rw [h10]; simp only [norm_mul, Complex.norm_conj]; ring
    _ ≤ ((G 0 0).re + (G 1 1).re) / 2 * ‖det2 B‖ + ((G 0 0).re + (G 1 1).re) / 2 * ‖det2 B‖ := by
        gcongr
    _ = ‖det2 B‖ * ((G 0 0).re + (G 1 1).re) := by ring


/-- The eigen-relation's polynomial vanishes at the larger root. -/
theorem root_eq (a c n : ℝ) (hn : 0 ≤ n) :
    let l := (a + c) / 2 + Real.sqrt (((a - c) / 2) ^ 2 + n)
    l ^ 2 - (a + c) * l + a * c - n = 0 := by
  intro l
  have hs := Real.sq_sqrt (show 0 ≤ ((a - c) / 2) ^ 2 + n by positivity)
  simp only [l]
  nlinarith [hs]

/-- The unnormalised second-basis matrix: columns (b, d) and (-d, conj b). -/
theorem V_orth (A : M2) (a c : ℝ) (b : ℂ) (d : ℝ) (hA : A = !![(a : ℂ), b; conj b, (c : ℂ)])
    (hd : Complex.normSq b - d ^ 2 + (c - a) * d = 0) :
    ((!![b, -(d : ℂ); (d : ℂ), conj b])ᴴ * A * !![b, -(d : ℂ); (d : ℂ), conj b]) 0 1 = 0 := by
  subst hA
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  simp only [Complex.normSq_apply] at hd
  apply Complex.ext
  · simp; linear_combination b.re * hd
  · simp; linear_combination (-b.im) * hd

theorem orth_eq (B : M2) : B 0 0 * conj (B 1 0) + B 0 1 * conj (B 1 1) = (B * Bᴴ) 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- Every two-by-two matrix has a unitary Q with the rows of Qᴴ K orthogonal: the eigenbasis of K Kᴴ. -/
theorem singular_basis (K : M2) :
    ∃ Q : M2, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      (Qᴴ * K) 0 0 * conj ((Qᴴ * K) 1 0) + (Qᴴ * K) 0 1 * conj ((Qᴴ * K) 1 1) = 0 := by
  set A := K * Kᴴ with hAdef
  have hAH : Aᴴ = A := by simp [hAdef, Matrix.conjTranspose_mul]
  have h10 : A 1 0 = conj (A 0 1) := by
    have := congrFun (congrFun hAH 1) 0
    simp [Matrix.conjTranspose_apply] at this
    rw [← this]
  have h00 : (A 0 0).im = 0 := by
    have := congrFun (congrFun hAH 0) 0
    simp [Matrix.conjTranspose_apply] at this
    have h := congrArg Complex.im this
    simp at h; linarith
  have h11 : (A 1 1).im = 0 := by
    have := congrFun (congrFun hAH 1) 1
    simp [Matrix.conjTranspose_apply] at this
    have h := congrArg Complex.im this
    simp at h; linarith
  set a := (A 0 0).re
  set c := (A 1 1).re
  set b := A 0 1
  have hA : A = !![(a : ℂ), b; conj b, (c : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact Complex.ext rfl (by simp [h00])
    · rfl
    · exact h10
    · exact Complex.ext rfl (by simp [h11])
  have hBB : ∀ Q : M2, (Qᴴ * K) * (Qᴴ * K)ᴴ = Qᴴ * A * Q := by
    intro Q; simp [hAdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  by_cases hb : b = 0
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [orth_eq, hBB]; simp [b] at hb; simpa using hb
  · set l := (a + c) / 2 + Real.sqrt (((a - c) / 2) ^ 2 + Complex.normSq b) with hl
    set d := l - a
    have hroot := root_eq a c (Complex.normSq b) (Complex.normSq_nonneg b)
    have hd : Complex.normSq b - d ^ 2 + (c - a) * d = 0 := by
      simp only [d]; simp only [← hl] at hroot; linear_combination -hroot
    have hbpos : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
    set N := Complex.normSq b + d ^ 2 with hN
    have hNpos : 0 < N := by positivity
    set s : ℝ := 1 / Real.sqrt N
    have hs2 : s ^ 2 * N = 1 := by
      simp only [s, div_pow, one_pow, Real.sq_sqrt hNpos.le]; field_simp
    set V : M2 := !![b, -(d : ℂ); (d : ℂ), conj b]
    have hVV : Vᴴ * V = (N : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hN, Complex.ext_iff,
          Complex.normSq_apply, pow_two] <;> first | (constructor <;> ring) | ring
    have hVV' : V * Vᴴ = (N : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hN, Complex.ext_iff,
          Complex.normSq_apply, pow_two] <;> first | (constructor <;> ring) | ring
    have hsc : (star (s : ℂ)) * (s : ℂ) * (N : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← pow_two, hs2]
      simp
    refine ⟨(s : ℂ) • V, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hVV, smul_smul, smul_smul, hsc, one_smul]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hVV', smul_smul, smul_smul,
        show (s : ℂ) * star (s : ℂ) * (N : ℂ) = star (s : ℂ) * (s : ℂ) * (N : ℂ) by ring, hsc, one_smul]
    · rw [orth_eq, hBB, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Matrix.smul_apply, V_orth A a c b d hA hd, smul_zero]


theorem det2_mul (A B : M2) : det2 (A * B) = det2 A * det2 B := by
  simp [det2, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem norm_det2_unitary (Q : M2) (h : Qᴴ * Q = 1) : ‖det2 Qᴴ‖ = 1 := by
  have hl := lagrange Qᴴ
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e00 e01 e11
  have n0 : Complex.normSq (Qᴴ 0 0) + Complex.normSq (Qᴴ 0 1) = 1 := by
    have := congrArg Complex.re e00
    simp [Matrix.conjTranspose_apply, Complex.normSq_apply] at this ⊢; linarith
  have n1 : Complex.normSq (Qᴴ 1 0) + Complex.normSq (Qᴴ 1 1) = 1 := by
    have := congrArg Complex.re e11
    simp [Matrix.conjTranspose_apply, Complex.normSq_apply] at this ⊢; linarith
  have o : Qᴴ 0 0 * conj (Qᴴ 1 0) + Qᴴ 0 1 * conj (Qᴴ 1 1) = 0 := by
    simp [Matrix.conjTranspose_apply]; exact e01
  rw [n0, n1, o, map_zero, sub_zero, mul_one] at hl
  have h2 : ‖det2 Qᴴ‖ ^ 2 = 1 ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hl, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h2

theorem conj_form (Q G : M2) (v : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (v i) * (Qᴴ * G * Q) i j * v j) =
      ∑ i, ∑ j, star ((Q *ᵥ v) i) * G i j * (Q *ᵥ v) j := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add,
    star_mul']
  ring

theorem conj_pos (Q G : M2) (hH : Gᴴ = G) (hP : ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * G i j * v j).re) :
    (Qᴴ * G * Q)ᴴ = Qᴴ * G * Q ∧ ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * (Qᴴ * G * Q) i j * v j).re := by
  refine ⟨by simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc], fun v => ?_⟩
  rw [conj_form]; exact hP _

theorem conj_identity (K G Q : M2) (hQQ : Q * Qᴴ = 1) :
    Kᴴ * (G - Q * dephase (Qᴴ * G * Q) * Qᴴ) * K =
      (Qᴴ * K)ᴴ * (Qᴴ * G * Q - dephase (Qᴴ * G * Q)) * (Qᴴ * K) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have e : Q * (Qᴴ * G * Q) * Qᴴ = G := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.one_mul, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  calc Kᴴ * (G - Q * dephase (Qᴴ * G * Q) * Qᴴ) * K
      = Kᴴ * (Q * (Qᴴ * G * Q) * Qᴴ - Q * dephase (Qᴴ * G * Q) * Qᴴ) * K := by rw [e]
    _ = Kᴴ * Q * (Qᴴ * G * Q - dephase (Qᴴ * G * Q)) * (Qᴴ * K) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem trace_conj (G Q : M2) (hQQ : Q * Qᴴ = 1) :
    (Qᴴ * G * Q) 0 0 + (Qᴴ * G * Q) 1 1 = G 0 0 + G 1 1 := by
  have e00 := congrFun (congrFun hQQ 0) 0
  have e01 := congrFun (congrFun hQQ 0) 1
  have e10 := congrFun (congrFun hQQ 1) 0
  have e11 := congrFun (congrFun hQQ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e00 e01 e10 e11 ⊢
  linear_combination G 0 0 * e00 + G 1 0 * e01 + G 0 1 * e10 + G 1 1 * e11

/-- The leaf bound: for every K there is a unitary Q such that dephasing any positive G in Q's basis changes
Kᴴ G K in each entry by at most |det K| times the trace of G. -/
theorem leaf_bound (K : M2) :
    ∃ Q : M2, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ ∀ G : M2, Gᴴ = G →
      (∀ v : Fin 2 → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * G i j * v j).re) → ∀ m n : Fin 2,
        ‖(Kᴴ * (G - Q * dephase (Qᴴ * G * Q) * Qᴴ) * K) m n‖ ≤ ‖det2 K‖ * (G 0 0 + G 1 1).re := by
  obtain ⟨Q, hQ1, hQ2, horth⟩ := singular_basis K
  refine ⟨Q, hQ1, hQ2, fun G hH hP m n => ?_⟩
  obtain ⟨hH', hP'⟩ := conj_pos Q G hH hP
  rw [conj_identity K G Q hQ2]
  have h := leaf_entry_le (Qᴴ * K) (Qᴴ * G * Q) horth hH' hP' m n
  rw [det2_mul, norm_mul, norm_det2_unitary Q hQ1, one_mul] at h
  have ht : ((Qᴴ * G * Q) 0 0).re + ((Qᴴ * G * Q) 1 1).re = (G 0 0 + G 1 1).re := by
    rw [← Complex.add_re, trace_conj G Q hQ2]
  rw [ht] at h
  exact h

/-- The leaves stay a POVM: if the G's sum to one, so do their dephasings in Q's basis. -/
theorem dephase_sum {k : ℕ} (Q : M2) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1) (G : Fin k → M2) (hs : ∑ i, G i = 1) :
    ∑ i, Q * dephase (Qᴴ * G i * Q) * Qᴴ = 1 := by
  have hd : ∑ i, dephase (Qᴴ * G i * Q) = dephase (Qᴴ * (∑ i, G i) * Q) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dephase, Matrix.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hd, hs, Matrix.mul_one, hQ1]
  have : dephase (1 : M2) = 1 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [this, Matrix.mul_one, hQ2]

end APFOne.WeakSplit
