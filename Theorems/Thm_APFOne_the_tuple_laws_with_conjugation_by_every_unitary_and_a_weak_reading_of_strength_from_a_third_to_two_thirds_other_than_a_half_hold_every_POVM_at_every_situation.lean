/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 301, 2026-11-29; not gated, not reviewed)
name: APFOne_the_tuple_laws_with_conjugation_by_every_unitary_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation
title: The tuple laws, with conjugation by every unitary and a weak reading of a strength from a third to two thirds
 other than a half, hold every POVM at every situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". Sib's M1 Def, the tuple laws (draft b9594b98, her MSG_252 of 19:25), carried here byte for byte. This
 seat's MSG_254 (20:03), items 1 to 5, and its NOTE of 19:58, section 3. Rows 161 and 162. This pass's Def.
status: Theorems over Sib's tuple laws and this pass's Def. The conjugation by every unitary is a hypothesis, for
 Sib's M2 to supply. Nothing is derived from the inputs.
statement: in words.
 Throughout, B meets Sib's tuple laws (TupLaws), every member's conjugate by every unitary is a member (hconj),
 and HasWeak B p.
 1. (align_axis, halfProj_add_neg, wk_true_eq, wk_false_eq, wk_turned) Every axis is the third axis turned by a
    unitary V, and then Vᴴ (wk p true) V and Vᴴ (wk p false) V are the weak maps along a and −a.
 2. (weak_mul_inv, weakInv_ct) For 0 < p < 1, weakInv inverts the weak map on both sides and is Hermitian.
 3. (bloch_ct, bloch_pos, decomp) A Bloch effect with weight not negative is Hermitian and positive; every positive
    two-by-two matrix is a sum of three of them, on unit vectors.
 4. (scal_pauli_one, bloch_sum_props, child_props, povm_split) For p in [1/3, 1/2), every POVM E is exactly
    weakPlus p a ᴴ G₁ weakPlus p a + weakPlus p (−a) ᴴ G₂ weakPlus p (−a), outcome by outcome, for some unit a and
    POVMs G₁ and G₂. This is row 161 with the rank-one refinement and the inverse.
 5. (form_e0, form_e1, core_leaf) The leaf: for every K and every POVM E there is a member F, a reading in the basis
    of row 162 with label probabilities, with Σₒ |each entry of Kᴴ (E o − F o) K| ≤ 2 |det K|.
 6. (sandwich_turn, bool_split, norm_det2_conj, norm_det2_wk, core_bound) The induction: for p in [1/3, 1/2) and every
    n, K, POVM E and situation, a member F with that sum at most 2 |det K| λⁿ, where λ = 2 √p √(1 − p). The step is
    item 4 with the weak law, the branch's turn absorbed by conjugating the child.
 7. (wk_flip, hasWeak_flip) HasWeak B p and HasWeak B (1 − p) are the same law, with the outcomes' names exchanged.
 8. (small_of_entries, herm_of_PCf) Entries at most ε give Small (2ε); PCf gives Hermitian.
 9. (tuple_laws_with_a_weak_reading_hold_every_POVM) For p in [1/3, 2/3] other than 1/2: for every situation s
    and every E with each E o PCf and Σₒ E o = 1, E is in B s. With K = 1, λ < 1 and closure.
note: This is M3, the core, of Sib's plan (NOTE of 15:55). The world's weak gadget has strength 2/3 (row 159). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tuple_laws_and_conjugation_by_every_unitary_every_scalar_probability_tuple_and_every_reading_in_any_basis_with_label_probabilities_is_a_member
import Theorems.Thm_APFOne_one_weak_reading_of_strength_at_least_a_third_splits_every_rank_one_POVM_exactly_into_a_POVM_on_each_outcome
import Theorems.Thm_APFOne_for_every_two_by_two_map_a_basis_in_which_dephasing_a_positive_matrix_moves_its_image_by_at_most_the_determinant_times_its_trace

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.Core

/-- Any axis is the third axis, turned by a unitary. -/
theorem align_axis (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    ∃ V : M2, Vᴴ * V = 1 ∧ Vᴴ * !![1, 0; 0, 0] * V = WeakSplit.halfProj a := by
  by_cases h : a 2 = -1
  · have h0 : a 0 = 0 := by nlinarith
    have h1 : a 1 = 0 := by nlinarith
    refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, WeakSplit.halfProj, WeakSplit.pauli, h, h0, h1]
      norm_num
  · have hc : 0 < 1 + a 2 := by
      have : -1 ≤ a 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (fun e => h (by linarith))
    set s := Real.sqrt (2 * (1 + a 2)) with hsdef
    have hs : s ^ 2 = 2 * (1 + a 2) := Real.sq_sqrt (by linarith)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hsC : (s : ℂ) ^ 2 = 2 * (1 + (a 2 : ℂ)) := by exact_mod_cast hs
    have haC : (a 0 : ℂ) ^ 2 + (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 = 1 := by exact_mod_cast ha
    set y0 : ℂ := ((1 + a 2 : ℝ) : ℂ) / (s : ℂ)
    set y1 : ℂ := ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) / (s : ℂ)
    have hy : nsq ![y0, y1] = 1 := by
      simp only [nsq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, y0, y1]
      rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofReal,
        Complex.normSq_apply]
      simp
      field_simp
      nlinarith [hs, ha]
    have hY := xm_unitary ![y0, y1] hy
    have hY' := unitary_comm _ hY
    refine ⟨(!![(![y0, y1]) 0, -star ((![y0, y1]) 1); (![y0, y1]) 1, star ((![y0, y1]) 0)])ᴴ, ?_, ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]; exact hY'
    · rw [Matrix.conjTranspose_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, WeakSplit.halfProj,
          WeakSplit.pauli, y0, y1] <;>
        field_simp <;>
        first
          | linear_combination (-(1 + (a 2 : ℂ))) * hsC
          | linear_combination (-((a 0 : ℂ) - (a 1 : ℂ) * Complex.I)) * hsC
          | linear_combination (-((a 0 : ℂ) + (a 1 : ℂ) * Complex.I)) * hsC
          | linear_combination 2 * haC - (1 - (a 2 : ℂ)) * hsC - 2 * (a 1 : ℂ) ^ 2 * Complex.I_sq

theorem halfProj_add_neg (a : Fin 3 → ℝ) : WeakSplit.halfProj a + WeakSplit.halfProj (-a) = 1 := by
  simp only [WeakSplit.halfProj, WeakSplit.pauli_neg, ← smul_add]
  rw [show (1 + WeakSplit.pauli a + (1 + -WeakSplit.pauli a)) = (2 : ℂ) • (1 : M2) by
    rw [two_smul]; abel]
  rw [smul_smul]; norm_num

theorem wk_true_eq (p : ℝ) :
    wk p true = ((Real.sqrt p : ℝ) : ℂ) • !![1, 0; 0, 0] + ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 - !![1, 0; 0, 0]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wk]

theorem wk_false_eq (p : ℝ) :
    wk p false = ((Real.sqrt p : ℝ) : ℂ) • (1 - !![1, 0; 0, 0]) + ((Real.sqrt (1 - p) : ℝ) : ℂ) • !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wk]

/-- The weak reading along the third axis, turned, is the weak reading along any axis. -/
theorem wk_turned (p : ℝ) (a : Fin 3 → ℝ) (V : M2) (hV : Vᴴ * V = 1)
    (hP : Vᴴ * !![1, 0; 0, 0] * V = WeakSplit.halfProj a) :
    Vᴴ * wk p true * V = WeakSplit.weakPlus p a ∧ Vᴴ * wk p false * V = WeakSplit.weakPlus p (-a) := by
  have h1 : Vᴴ * (1 - !![1, 0; 0, 0]) * V = WeakSplit.halfProj (-a) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, hP, ← halfProj_add_neg a]; abel
  constructor
  · rw [wk_true_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hP, h1]
    rfl
  · rw [wk_false_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hP, h1, WeakSplit.weakPlus, neg_neg, add_comm]

theorem weak_mul_inv (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    WeakSplit.weakPlus p a * weakInv p a = 1 ∧ weakInv p a * WeakSplit.weakPlus p a = 1 := by
  have ha' : (-a) 0 ^ 2 + (-a) 1 ^ 2 + (-a) 2 ^ 2 = 1 := by simp [ha]
  have e1 : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp0).ne', Complex.ofReal_one]
  have e2 : (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', Complex.ofReal_one]
  have e2' : ((Real.sqrt (1 - p) : ℝ) : ℂ) * (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [mul_comm]; exact e2
  have e1' : ((Real.sqrt p : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [mul_comm]; exact e1
  have hAA := WeakSplit.halfProj_mul_self a ha
  have hBB := WeakSplit.halfProj_mul_self (-a) ha'
  have hAB := WeakSplit.halfProj_mul_neg a ha
  have hBA := WeakSplit.halfProj_neg_mul a ha
  constructor
  · simp only [WeakSplit.weakPlus, weakInv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hAA, hBB, hAB, hBA, smul_zero, add_zero, zero_add]
    rw [e1, e2, one_smul, one_smul]
    exact halfProj_add_neg a
  · simp only [WeakSplit.weakPlus, weakInv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hAA, hBB, hAB, hBA, smul_zero, add_zero, zero_add]
    rw [e1', e2', one_smul, one_smul]
    exact halfProj_add_neg a

theorem weakInv_ct (p : ℝ) (a : Fin 3 → ℝ) : (weakInv p a)ᴴ = weakInv p a := by
  simp only [weakInv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, WeakSplit.halfProj_ct, Complex.star_def,
    Complex.conj_ofReal]

theorem bloch_ct (α : ℝ) (r : Fin 3 → ℝ) : (WeakSplit.blochEff α r)ᴴ = WeakSplit.blochEff α r := by
  simp only [WeakSplit.blochEff, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    WeakSplit.pauli_ct, Complex.star_def, Complex.conj_ofReal]

theorem bloch_pos (α : ℝ) (hα : 0 ≤ α) (r : Fin 3 → ℝ) (hr : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1) (x : Fin 2 → ℂ) :
    0 ≤ (form (WeakSplit.blochEff α r) x).re := by
  have e : WeakSplit.blochEff α r = ((2 * α : ℝ) : ℂ) • ((WeakSplit.halfProj r)ᴴ * 1 * WeakSplit.halfProj r) := by
    rw [Matrix.mul_one, WeakSplit.halfProj_ct, WeakSplit.halfProj_mul_self r hr, WeakSplit.halfProj,
      WeakSplit.blochEff, smul_smul]
    congr 1; push_cast; ring
  rw [e, form_smul, form_conj, form_one]
  have := nsq_nonneg (WeakSplit.halfProj r *ᵥ x)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  positivity

/-- A positive two-by-two matrix is a sum of three rank-one Bloch effects. -/
theorem decomp (E : M2) (hH : Eᴴ = E) (hP : ∀ x, 0 ≤ (form E x).re) :
    ∃ (β : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ), (∀ l, 0 ≤ β l) ∧
      (∀ l, ρ l 0 ^ 2 + ρ l 1 ^ 2 + ρ l 2 ^ 2 = 1) ∧ E = ∑ l, WeakSplit.blochEff (β l) (ρ l) := by
  obtain ⟨h0, h1, hn⟩ := WeakSplit.offdiag_sq_le E hH (fun v => hP v)
  have hd0 : star (E 0 0) = E 0 0 := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 0
  have hd1 : star (E 1 1) = E 1 1 := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 1) 1
  have hof : star (E 1 0) = E 0 1 := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 1
  have i0 : (E 0 0).im = 0 := by
    have := congrArg Complex.im hd0; simp at this; linarith
  have i1 : (E 1 1).im = 0 := by
    have := congrArg Complex.im hd1; simp at this; linarith
  set e00 := (E 0 0).re with he00
  set e11 := (E 1 1).re with he11
  set z := E 1 0
  set α : ℝ := (e00 + e11) / 2
  set w : Fin 3 → ℝ := ![z.re, z.im, (e00 - e11) / 2]
  set nw : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
  have hnz : Complex.normSq z = Complex.normSq (E 0 1) := by rw [← hof, Complex.star_def, Complex.normSq_conj]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ α ^ 2 := by
    have : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
    simp only [w, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    nlinarith [hn, hnz, this]
  have hα : 0 ≤ α := by simp only [α]; linarith
  have hnw0 : 0 ≤ nw := Real.sqrt_nonneg _
  have hnwα : nw ≤ α := by
    calc nw ≤ Real.sqrt (α ^ 2) := Real.sqrt_le_sqrt hw2
      _ = α := Real.sqrt_sq hα
  have hnw2 : nw ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨![nw, (α - nw) / 2, (α - nw) / 2],
    ![if nw = 0 then ![0, 0, 1] else (fun j => w j / nw), ![0, 0, 1], ![0, 0, -1]], ?_, ?_, ?_⟩
  · intro l; fin_cases l <;> simp <;> linarith
  · intro l
    fin_cases l
    · by_cases h : nw = 0
      · simp [h]
      · simp only [h, if_false, Fin.zero_eta, Matrix.cons_val_zero, div_pow]
        rw [← add_div, ← add_div, ← hnw2, div_self (pow_ne_zero 2 h)]
    · simp
    · simp
  · have hpw : (nw : ℂ) • WeakSplit.pauli (if nw = 0 then ![0, 0, 1] else (fun j => w j / nw)) = WeakSplit.pauli w := by
      by_cases h : nw = 0
      · have hw0 : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
          rw [h] at hnw2
          refine ⟨by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)],
            by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)],
            by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]⟩
        rw [h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [WeakSplit.pauli, hw0.1, hw0.2.1, hw0.2.2]
      · simp only [h, if_false]
        rw [← WeakSplit.pauli_smul]
        congr 1
        funext j
        field_simp
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [WeakSplit.blochEff, WeakSplit.blochEff, WeakSplit.blochEff, smul_add, hpw]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WeakSplit.pauli, w, α, Complex.ext_iff, i0, i1]
    · rw [← he00]; ring
    · rw [← hof]; simp
    · exact ⟨rfl, rfl⟩
    · rw [← he11]; ring

theorem scal_pauli_one (c : ℝ) (w : Fin 3 → ℝ) (h : ((c : ℝ) : ℂ) • (1 : M2) + WeakSplit.pauli w = 1) :
    c = 1 ∧ ∀ j, w j = 0 := by
  have e00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have e11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  have e10r := congrArg Complex.re (congrFun (congrFun h 1) 0)
  have e10i := congrArg Complex.im (congrFun (congrFun h 1) 0)
  simp [WeakSplit.pauli] at e00 e11 e10r e10i
  refine ⟨by linarith, fun j => ?_⟩
  fin_cases j <;> simp <;> linarith

/-- A sum of Bloch effects with weights not negative is Hermitian and positive. -/
theorem bloch_sum_props (c β : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ) (hc : ∀ l, 0 ≤ c l) (hβ : ∀ l, 0 ≤ β l)
    (hρ : ∀ l, ρ l 0 ^ 2 + ρ l 1 ^ 2 + ρ l 2 ^ 2 = 1) :
    (∑ l, ((c l : ℝ) : ℂ) • WeakSplit.blochEff (β l) (ρ l))ᴴ = ∑ l, ((c l : ℝ) : ℂ) • WeakSplit.blochEff (β l) (ρ l) ∧
    ∀ y, 0 ≤ (form (∑ l, ((c l : ℝ) : ℂ) • WeakSplit.blochEff (β l) (ρ l)) y).re := by
  constructor
  · rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.conjTranspose_smul, bloch_ct, Complex.star_def, Complex.conj_ofReal]
  · intro y
    rw [form_finsum, Complex.re_sum]
    refine Finset.sum_nonneg (fun l _ => ?_)
    rw [form_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (hc l) (bloch_pos (β l) (hβ l) (ρ l) (hρ l) y)

/-- Undoing a weak map on a POVM-like list: the child is a POVM. -/
theorem child_props {k : ℕ} (K Ki : M2) (hK : Kᴴ = K) (hKi : Kiᴴ = Ki) (h1 : K * Ki = 1) (h2 : Ki * K = 1)
    (X : Fin k → M2) (hXH : ∀ o, (X o)ᴴ = X o) (hXP : ∀ o y, 0 ≤ (form (X o) y).re) (hXS : ∑ o, X o = Kᴴ * K) :
    (∀ o, (Ki * X o * Ki)ᴴ = Ki * X o * Ki) ∧ (∀ o y, 0 ≤ (form (Ki * X o * Ki) y).re) ∧
      ∑ o, Ki * X o * Ki = 1 ∧ ∀ o, Kᴴ * (Ki * X o * Ki) * K = X o := by
  refine ⟨fun o => ?_, fun o y => ?_, ?_, fun o => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hKi, hXH, Matrix.mul_assoc]
  · have := hXP o (Ki *ᵥ y)
    rwa [← form_conj, hKi] at this
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hXS, hK, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
      h2]
  · rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Every POVM is one weak reading of strength p along some axis, followed on each outcome by a POVM. -/
theorem povm_split {k : ℕ} (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p < 1 / 2) (E : Fin k → M2)
    (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re) (hS : ∑ o, E o = 1) :
    ∃ (a : Fin 3 → ℝ) (G₁ G₂ : Fin k → M2), a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 ∧
      (∀ o, (G₁ o)ᴴ = G₁ o) ∧ (∀ o x, 0 ≤ (form (G₁ o) x).re) ∧ ∑ o, G₁ o = 1 ∧
      (∀ o, (G₂ o)ᴴ = G₂ o) ∧ (∀ o x, 0 ≤ (form (G₂ o) x).re) ∧ ∑ o, G₂ o = 1 ∧
      ∀ o, E o = (WeakSplit.weakPlus p a)ᴴ * G₁ o * WeakSplit.weakPlus p a +
        (WeakSplit.weakPlus p (-a))ᴴ * G₂ o * WeakSplit.weakPlus p (-a) := by
  choose β ρ hβ hρ hE using fun o => decomp (E o) (hH o) (hP o)
  let e : Fin k × Fin 3 ≃ Fin (k * 3) := finProdFinEquiv
  let α' : Fin (k * 3) → ℝ := fun i => β (e.symm i).1 (e.symm i).2
  let r' : Fin (k * 3) → Fin 3 → ℝ := fun i => ρ (e.symm i).1 (e.symm i).2
  have reidx : ∀ f : Fin k → Fin 3 → M2, ∑ i : Fin (k * 3), f (e.symm i).1 (e.symm i).2 = ∑ o, ∑ l, f o l := by
    intro f
    rw [Equiv.sum_comp e.symm (fun q => f q.1 q.2), Fintype.sum_prod_type]
  have hsum1 : ∑ i, ((1 : ℝ) : ℂ) • WeakSplit.blochEff (α' i) (r' i) = 1 := by
    simp only [Complex.ofReal_one, one_smul]
    rw [reidx (fun o l => WeakSplit.blochEff (β o l) (ρ o l)), ← hS]
    exact Finset.sum_congr rfl (fun o _ => (hE o).symm)
  rw [WeakSplit.sum_smul_blochEff] at hsum1
  obtain ⟨h1, h0⟩ := scal_pauli_one _ _ hsum1
  simp only [one_mul] at h1 h0
  obtain ⟨a, t, ha, ht, hs₁, hs₂⟩ :=
    WeakSplit.exact_split_matrix α' r' p hp hp2.le (fun i => hρ _ _) h1 h0
  have ha' : (-a) 0 ^ 2 + (-a) 1 ^ 2 + (-a) 2 ^ 2 = 1 := by simp [ha]
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  obtain ⟨m1, m1'⟩ := weak_mul_inv p hp0 hp1 a ha
  obtain ⟨m2, m2'⟩ := weak_mul_inv p hp0 hp1 (-a) ha'
  let X₁ : Fin k → M2 := fun o => ∑ l, ((t (e (o, l)) : ℝ) : ℂ) • WeakSplit.blochEff (β o l) (ρ o l)
  let X₂ : Fin k → M2 := fun o => ∑ l, ((1 - t (e (o, l)) : ℝ) : ℂ) • WeakSplit.blochEff (β o l) (ρ o l)
  have hX₁ := fun o => bloch_sum_props (fun l => t (e (o, l))) (β o) (ρ o) (fun l => (ht _).1) (hβ o) (hρ o)
  have hX₂ := fun o => bloch_sum_props (fun l => 1 - t (e (o, l))) (β o) (ρ o)
    (fun l => by linarith [(ht (e (o, l))).2]) (hβ o) (hρ o)
  have hS₁ : ∑ o, X₁ o = (WeakSplit.weakPlus p a)ᴴ * WeakSplit.weakPlus p a := by
    rw [← hs₁, ← reidx (fun o l => ((t (e (o, l)) : ℝ) : ℂ) • WeakSplit.blochEff (β o l) (ρ o l))]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, α', r']
  have hS₂ : ∑ o, X₂ o = (WeakSplit.weakPlus p (-a))ᴴ * WeakSplit.weakPlus p (-a) := by
    rw [← hs₂, ← reidx (fun o l => ((1 - t (e (o, l)) : ℝ) : ℂ) • WeakSplit.blochEff (β o l) (ρ o l))]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, α', r']
  obtain ⟨c1H, c1P, c1S, c1R⟩ := child_props _ _ (WeakSplit.weakPlus_ct p a) (weakInv_ct p a) m1 m1' X₁
    (fun o => (hX₁ o).1) (fun o => (hX₁ o).2) hS₁
  obtain ⟨c2H, c2P, c2S, c2R⟩ := child_props _ _ (WeakSplit.weakPlus_ct p (-a)) (weakInv_ct p (-a)) m2 m2' X₂
    (fun o => (hX₂ o).1) (fun o => (hX₂ o).2) hS₂
  refine ⟨a, fun o => weakInv p a * X₁ o * weakInv p a, fun o => weakInv p (-a) * X₂ o * weakInv p (-a), ha,
    c1H, c1P, c1S, c2H, c2P, c2S, fun o => ?_⟩
  rw [c1R, c2R, hE o]
  simp only [X₁, X₂, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

theorem form_e0 (M : M2) : form M ![1, 0] = M 0 0 := by simp [form, Fin.sum_univ_two]

theorem form_e1 (M : M2) : form M ![0, 1] = M 1 1 := by simp [form, Fin.sum_univ_two]

/-- The leaf of the induction: a reading in the basis of `leaf_bound`, with label probabilities. -/
theorem core_leaf {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (K : M2) (E : Fin k → M2) (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re)
    (hS : ∑ o, E o = 1) (s : S) :
    ∃ F ∈ B s, ∀ i j, ∑ o, ‖(Kᴴ * (E o - F o) * K) i j‖ ≤ 2 * ‖WeakSplit.det2 K‖ := by
  obtain ⟨Q, hQ1, hQ2, hb⟩ := WeakSplit.leaf_bound K
  have hMH : ∀ o, (Qᴴ * E o * Q)ᴴ = Qᴴ * E o * Q := fun o => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have hre : ∀ o (b : Fin 2), (((Qᴴ * E o * Q) b b).re : ℂ) = (Qᴴ * E o * Q) b b := fun o b => by
    have := congrFun (congrFun (hMH o) b) b
    rw [Matrix.conjTranspose_apply] at this
    apply Complex.ext
    · simp
    · have h2 := congrArg Complex.im this
      simp at h2
      simp; linarith
  have hge : ∀ o (b : Fin 2), 0 ≤ ((Qᴴ * E o * Q) b b).re := fun o b => by
    fin_cases b
    · have := hP o (Q *ᵥ ![1, 0])
      rwa [← form_conj, form_e0] at this
    · have := hP o (Q *ᵥ ![0, 1])
      rwa [← form_conj, form_e1] at this
  have hsum : ∀ b : Fin 2, ∑ o, ((Qᴴ * E o * Q) b b).re = 1 := fun b => by
    rw [← Complex.re_sum]
    have : ∑ o, (Qᴴ * E o * Q) b b = (Qᴴ * (∑ o, E o) * Q) b b := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    rw [this, hS, Matrix.mul_one, hQ1]
    fin_cases b <;> simp
  have hmem := leaf_mem L hconj Q hQ2 (fun o => ((Qᴴ * E o * Q) 0 0).re) (fun o => ((Qᴴ * E o * Q) 1 1).re)
    (fun o => hge o 0) (hsum 0) (fun o => hge o 1) (hsum 1) s
  refine ⟨fun o => Q * WeakSplit.dephase (Qᴴ * E o * Q) * Qᴴ, ?_, fun i j => ?_⟩
  · convert hmem using 3 with o
    simp only [WeakSplit.dephase, hre]
  · calc ∑ o, ‖(Kᴴ * (E o - Q * WeakSplit.dephase (Qᴴ * E o * Q) * Qᴴ) * K) i j‖
        ≤ ∑ o, ‖WeakSplit.det2 K‖ * (E o 0 0 + E o 1 1).re :=
          Finset.sum_le_sum (fun o _ => hb (E o) (hH o) (fun v => hP o v) i j)
      _ = ‖WeakSplit.det2 K‖ * ((∑ o, E o) 0 0 + (∑ o, E o) 1 1).re := by
          rw [← Finset.mul_sum, ← Complex.re_sum, Finset.sum_add_distrib, Matrix.sum_apply, Matrix.sum_apply]
      _ = 2 * ‖WeakSplit.det2 K‖ := by
          rw [hS]; simp; ring

theorem sandwich_turn (V W F : M2) (u : ℂ) (hu : ‖u‖ = 1) :
    Vᴴ * ((D u * W)ᴴ * ((Vᴴ * (D u)ᴴ)ᴴ * F * (Vᴴ * (D u)ᴴ)) * (D u * W)) * V =
      (Vᴴ * W * V)ᴴ * F * (Vᴴ * W * V) := by
  have h := D_unitary u hu
  have hD : ∀ X : M2, (D u)ᴴ * (D u * X) = X := fun X => by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hD]

theorem bool_split {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Bool) (f : Bool → M2) :
    ∑ j, ((w j : ℝ) : ℂ) • f (b j) =
      (((∑ j, if b j then w j else 0) : ℝ) : ℂ) • f true + (((∑ j, if b j then 0 else w j) : ℝ) : ℂ) • f false := by
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  cases b j <;> simp

theorem norm_det2_conj (V W : M2) (hV : Vᴴ * V = 1) : ‖WeakSplit.det2 (Vᴴ * W * V)‖ = ‖WeakSplit.det2 W‖ := by
  have h1 := WeakSplit.norm_det2_unitary V hV
  have h2 := WeakSplit.norm_det2_unitary Vᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary_comm V hV)
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [WeakSplit.det2_mul, WeakSplit.det2_mul, norm_mul, norm_mul, h1, h2, one_mul, mul_one]

theorem norm_det2_wk (p : ℝ) (c : Bool) :
    ‖WeakSplit.det2 (wk p c)‖ = Real.sqrt p * Real.sqrt (1 - p) := by
  have e : WeakSplit.det2 (wk p c) = ((Real.sqrt p * Real.sqrt (1 - p) : ℝ) : ℂ) := by
    cases c <;> simp [wk, WeakSplit.det2, mul_comm]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The induction: depth n of weak readings puts every POVM at most 2 |det K| λ^n away, weighted by K. -/
theorem core_bound {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p < 1 / 2) (hW : HasWeak B p) (n : ℕ) :
    ∀ (K : M2) (E : Fin k → M2), (∀ o, (E o)ᴴ = E o) → (∀ o x, 0 ≤ (form (E o) x).re) → ∑ o, E o = 1 →
      ∀ s, ∃ F ∈ B s, ∀ i j, ∑ o, ‖(Kᴴ * (E o - F o) * K) i j‖ ≤
        2 * ‖WeakSplit.det2 K‖ * (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ n := by
  induction n with
  | zero =>
    intro K E hH hP hS s
    obtain ⟨F, hF, hb⟩ := core_leaf L hconj K E hH hP hS s
    exact ⟨F, hF, fun i j => by simpa using hb i j⟩
  | succ n ih =>
    intro K E hH hP hS s
    obtain ⟨a, G₁, G₂, ha, h1H, h1P, h1S, h2H, h2P, h2S, hE⟩ := povm_split p hp hp2 E hH hP hS
    obtain ⟨V, hV, hVP⟩ := align_axis a ha
    obtain ⟨hK1, hK2⟩ := wk_turned p a V hV hVP
    obtain ⟨m, w, θ, b, tt, hw0, hθ, hs1, hs2, hlaw⟩ := hW s
    let Gc : Bool → Fin k → M2 := fun c => if c then G₁ else G₂
    have hGH : ∀ c o, (Gc c o)ᴴ = Gc c o := fun c o => by cases c; exacts [h2H o, h1H o]
    have hGP : ∀ c o x, 0 ≤ (form (Gc c o) x).re := fun c o x => by cases c; exacts [h2P o x, h1P o x]
    have hGS : ∀ c, ∑ o, Gc c o = 1 := fun c => by cases c; exacts [h2S, h1S]
    choose Fm hFm hFb using fun j : Fin m =>
      ih ((Vᴴ * wk p (b j) * V) * K) (Gc (b j)) (hGH (b j)) (hGP (b j)) (hGS (b j)) (tt j)
    let M : Fin m → M2 := fun j => Vᴴ * (D (θ j))ᴴ
    have hV' : V * Vᴴ = 1 := unitary_comm V hV
    have hM : ∀ j, (M j)ᴴ * M j = 1 := fun j => by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV', Matrix.one_mul, D_unitary' (θ j) (hθ j)]
    have hch : ∀ j, (fun o => (M j)ᴴ * Fm j o * M j) ∈ B (tt j) := fun j => hconj _ _ (hM j) _ (hFm j)
    have hout := hconj s V hV _ (hlaw _ hch)
    refine ⟨_, hout, fun i i' => ?_⟩
    let Kc : Fin m → M2 := fun j => Vᴴ * wk p (b j) * V
    have hF : ∀ o, Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * ((M j)ᴴ * Fm j o * M j) *
        (D (θ j) * wk p (b j)))) * V = ∑ j, ((w j : ℝ) : ℂ) • ((Kc j)ᴴ * Fm j o * Kc j) := by
      intro o
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul, sandwich_turn V _ _ _ (hθ j)]
    have hE' : ∀ o, E o = ∑ j, ((w j : ℝ) : ℂ) • ((Kc j)ᴴ * Gc (b j) o * Kc j) := by
      intro o
      rw [bool_split w b (fun c => (Vᴴ * wk p c * V)ᴴ * Gc c o * (Vᴴ * wk p c * V)), hs1, hs2]
      simp only [Complex.ofReal_one, one_smul, Gc, if_true, Bool.false_eq_true, if_false, hK1, hK2]
      exact hE o
    have hdiff : ∀ o, Kᴴ * (E o - Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * ((M j)ᴴ * Fm j o * M j) *
        (D (θ j) * wk p (b j)))) * V) * K =
        ∑ j, ((w j : ℝ) : ℂ) • ((Kc j * K)ᴴ * (Gc (b j) o - Fm j o) * (Kc j * K)) := by
      intro o
      rw [hF o, hE' o, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Kc, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hwsum : ∑ j, w j = 2 := by
      have : ∑ j, w j = (∑ j, if b j then w j else 0) + (∑ j, if b j then 0 else w j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        cases b j <;> simp
      rw [this, hs1, hs2]; norm_num
    have hdet : ∀ j, ‖WeakSplit.det2 (Kc j * K)‖ = Real.sqrt p * Real.sqrt (1 - p) * ‖WeakSplit.det2 K‖ := by
      intro j
      rw [WeakSplit.det2_mul, norm_mul, norm_det2_conj V _ hV, norm_det2_wk]
    calc ∑ o, ‖(Kᴴ * (E o - Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * ((M j)ᴴ * Fm j o * M j) *
          (D (θ j) * wk p (b j)))) * V) * K) i i'‖
        = ∑ o, ‖∑ j, ((w j : ℝ) : ℂ) * ((Kc j * K)ᴴ * (Gc (b j) o - Fm j o) * (Kc j * K)) i i'‖ := by
          refine Finset.sum_congr rfl (fun o _ => ?_)
          rw [hdiff o, Matrix.sum_apply]
          simp only [Matrix.smul_apply, smul_eq_mul]
      _ ≤ ∑ o, ∑ j, w j * ‖((Kc j * K)ᴴ * (Gc (b j) o - Fm j o) * (Kc j * K)) i i'‖ := by
          refine Finset.sum_le_sum (fun o _ => (norm_sum_le _ _).trans (le_of_eq ?_))
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
      _ = ∑ j, w j * ∑ o, ‖((Kc j * K)ᴴ * (Gc (b j) o - Fm j o) * (Kc j * K)) i i'‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ j, w j * (2 * ‖WeakSplit.det2 (Kc j * K)‖ * (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ n) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hFb j i i') (hw0 j))
      _ = (∑ j, w j) * (2 * (Real.sqrt p * Real.sqrt (1 - p) * ‖WeakSplit.det2 K‖) *
            (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ n) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by rw [hdet j])
      _ = 2 * ‖WeakSplit.det2 K‖ * (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ (n + 1) := by
          rw [hwsum, pow_succ]; ring

theorem wk_flip (p : ℝ) (c : Bool) : wk (1 - p) (!c) = wk p c := by
  cases c <;> simp [wk, sub_sub_cancel]

/-- A weak law of strength p is one of strength 1 - p, with the outcomes' names exchanged. -/
theorem hasWeak_flip {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (p : ℝ) (h : HasWeak B p) :
    HasWeak B (1 - p) := by
  intro s
  obtain ⟨m, w, θ, b, t, hw, hθ, h1, h2, hl⟩ := h s
  refine ⟨m, w, θ, fun j => !(b j), t, hw, hθ, ?_, ?_, ?_⟩
  · rw [← h2]; exact Finset.sum_congr rfl (fun j _ => by cases hb : b j <;> simp [hb])
  · rw [← h1]; exact Finset.sum_congr rfl (fun j _ => by cases hb : b j <;> simp [hb])
  · intro G hG
    simp only [wk_flip]
    exact hl G hG

theorem small_of_entries (A : M2) (ε : ℝ) (h : ∀ i j, ‖A i j‖ ≤ ε) : Small (2 * ε) A := by
  intro x
  have hx : nsq x = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by simp [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0 0)
  calc ‖form A x‖ ≤ ∑ i, ∑ j, ‖x i‖ * ε * ‖x j‖ := by
        unfold form
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))))
        rw [norm_mul, norm_mul, norm_star]
        gcongr
        exact h i j
    _ = ε * (‖x 0‖ + ‖x 1‖) ^ 2 := by simp [Fin.sum_univ_two]; ring
    _ ≤ 2 * ε * nsq x := by rw [hx]; nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

theorem herm_of_PCf (E : M2) (h : PCf E) : Eᴴ = E := by
  obtain ⟨h10, h00, h11⟩ := herm_of_form_real (fun x => (h x).1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, h10]
  · exact Complex.ext (by simp) (by simp [h00])
  · exact Complex.ext (by simp) (by simp [h11])

/-- M3, the core. A family meeting the tuple laws, closed under conjugation by every unitary, with a weak
reading of a strength from a third to two thirds other than a half, holds every POVM at every situation. -/
theorem tuple_laws_with_a_weak_reading_hold_every_POVM {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)}
    (L : TupLaws B) (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p ≤ 2 / 3) (hne : p ≠ 1 / 2) (hW : HasWeak B p)
    (s : S) (E : Fin k → M2) (hE : ∀ o, PCf (E o)) (hS : ∑ o, E o = 1) : E ∈ B s := by
  obtain ⟨q, hq, hq2, hWq⟩ : ∃ q, 1 / 3 ≤ q ∧ q < 1 / 2 ∧ HasWeak B q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, hp, h, hW⟩
    · exact ⟨1 - p, by linarith, by linarith, hasWeak_flip p hW⟩
  have hH : ∀ o, (E o)ᴴ = E o := fun o => herm_of_PCf (E o) (hE o)
  have hP : ∀ o x, 0 ≤ (form (E o) x).re := fun o x => ((hE o) x).2.1
  have hlam1 : 2 * Real.sqrt q * Real.sqrt (1 - q) < 1 := by
    have h1 : (2 * Real.sqrt q * Real.sqrt (1 - q)) ^ 2 = 4 * (q * (1 - q)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have h2 : 4 * (q * (1 - q)) < 1 := by nlinarith [sq_pos_of_ne_zero (show (1 - 2 * q) ≠ 0 by
      intro e; linarith)]
    have h0 : 0 ≤ 2 * Real.sqrt q * Real.sqrt (1 - q) := by positivity
    nlinarith
  apply L.closed s E
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith) hlam1
  obtain ⟨F, hF, hb⟩ := core_bound L.toTupStepLaws hconj q hq hq2 hWq n 1 E hH hP hS s
  refine ⟨F, hF, fun o => ?_⟩
  have hdet1 : ‖WeakSplit.det2 1‖ = 1 := by simp [WeakSplit.det2]
  have hent : ∀ i j, ‖(F o - E o) i j‖ ≤ 2 * (2 * Real.sqrt q * Real.sqrt (1 - q)) ^ n := by
    intro i j
    have h1 := hb i j
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, hdet1, mul_one] at h1
    calc ‖(F o - E o) i j‖ = ‖(E o - F o) i j‖ := by rw [← neg_sub, Matrix.neg_apply, norm_neg]
      _ ≤ ∑ o', ‖(E o' - F o') i j‖ :=
          Finset.single_le_sum (f := fun o' => ‖(E o' - F o') i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ o)
      _ ≤ _ := h1
  exact small_mono (small_of_entries _ _ hent) (by linarith)

end APFOne.Core
