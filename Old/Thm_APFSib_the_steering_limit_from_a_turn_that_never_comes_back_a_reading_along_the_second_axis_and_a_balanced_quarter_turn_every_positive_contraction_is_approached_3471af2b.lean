/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_steering_limit_from_a_turn_that_never_comes_back_a_reading_along_the_second_axis_and_a_balanced_quarter_turn_every_positive_contraction_is_approached
title: The steering limit. For any family of sets of approachable effects that meets the laws of a turn about the third axis by a turn that never comes back, a reading along the second axis, and a quarter-turn instrument whose successes turn by a balanced quarter turn and whose misses turn about the third axis: the coins give every multiple of one between nought and one, the sets are closed under every turn about the third axis, and every positive contraction is in every set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 06:59 Pacific: "Let's finish effect"; 07:38: "Yes", to the apparatus
 condition carried as a named condition. This seat's definition file of the same day (APFSib.Steering). Mathlib's
 density of the multiples of an irrational number (dense_addSubgroupClosure_pair_iff).
status: Theorems about two by two complex matrices and the laws as hypotheses. No world is named. Which world meets the
 laws, and under which conditions, is a separate question.
statement: in words.
 1. The form adds, scales, and is carried by a matrix to its conjugate; a matrix of length one preserves sizes.
 2. Small adds, scales, and is kept by turning with a matrix of length one; a matrix small in the form has every entry
    at most twice as large.
 3. A turn whose powers never come back: for every nearness, one bound serves every target on the circle.
 4. Under the laws: the coins give every multiple of one between nought and one, in every set.
 5. Under the laws: every set is closed under every turn about the third axis.
 6. Under the laws: every reading along the second axis, turned to any direction on the circle, with any two weights
    between nought and one, is in every set.
 7. A balanced quarter turn and one turn about the third axis bring any matrix real in the form, between nought and the
    vector's size, to a reading of that kind.
 8. Under the laws: every positive contraction, and every matrix real in the form between nought and the vector's size,
    is in every set.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false

open Matrix

namespace APFSib.Steering

/-! ## 1. The form -/

theorem form_add (A B : M2) (x : Fin 2 → ℂ) : form (A + B) x = form A x + form B x := by
  simp only [form, Matrix.add_apply, Fin.sum_univ_two]; ring

theorem form_sub (A B : M2) (x : Fin 2 → ℂ) : form (A - B) x = form A x - form B x := by
  simp only [form, Matrix.sub_apply, Fin.sum_univ_two]; ring

theorem form_smul (c : ℂ) (A : M2) (x : Fin 2 → ℂ) : form (c • A) x = c * form A x := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

theorem form_zero (x : Fin 2 → ℂ) : form 0 x = 0 := by
  simp [form]

theorem form_neg (A : M2) (x : Fin 2 → ℂ) : form (-A) x = - form A x := by
  simp only [form, Matrix.neg_apply, Fin.sum_univ_two]; ring

theorem form_finsum {ι : Type} (t : Finset ι) (A : ι → M2) (x : Fin 2 → ℂ) :
    form (∑ i ∈ t, A i) x = ∑ i ∈ t, form (A i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [form]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add, ih]

theorem form_one (x : Fin 2 → ℂ) : form 1 x = ((nsq x : ℝ) : ℂ) := by
  simp only [form, nsq, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, zero_mul, add_zero, zero_add,
    Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
  rfl

theorem form_conj (M A : M2) (x : Fin 2 → ℂ) : form (Mᴴ * A * M) x = form A (M *ᵥ x) := by
  simp only [form, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    star_add, star_mul']
  ring

theorem nsq_nonneg (x : Fin 2 → ℂ) : 0 ≤ nsq x := by
  simp only [nsq, Fin.sum_univ_two]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem nsq_mulVec (M : M2) (hM : Mᴴ * M = 1) (x : Fin 2 → ℂ) : nsq (M *ᵥ x) = nsq x := by
  have h := form_conj M 1 x
  rw [Matrix.mul_one, hM, form_one, form_one] at h
  exact_mod_cast h.symm

theorem unitary_comm (M : M2) (hM : Mᴴ * M = 1) : M * Mᴴ = 1 := mul_eq_one_comm.mp hM

theorem conjTranspose_unitary (M : M2) (hM : Mᴴ * M = 1) : (Mᴴ)ᴴ * Mᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]; exact unitary_comm M hM

/-! ## 2. Small -/

theorem small_mono {a b : ℝ} {X : M2} (h : Small a X) (hab : a ≤ b) : Small b X := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hab (nsq_nonneg x))

theorem small_add {a b : ℝ} {X Y : M2} (hX : Small a X) (hY : Small b Y) : Small (a + b) (X + Y) := fun x => by
  rw [form_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hX x) (hY x))

theorem small_smul {a : ℝ} {X : M2} (c : ℝ) (hc : 0 ≤ c) (hX : Small a X) : Small (c * a) (((c : ℝ) : ℂ) • X) :=
  fun x => by
  rw [form_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX x) hc

theorem small_neg {a : ℝ} {X : M2} (hX : Small a X) : Small a (-X) := fun x => by
  rw [form_neg, norm_neg]; exact hX x

theorem small_sub_comm {a : ℝ} {X Y : M2} (h : Small a (X - Y)) : Small a (Y - X) := by
  have := small_neg h; rwa [neg_sub] at this

theorem small_conj {a : ℝ} {X : M2} (M : M2) (hM : Mᴴ * M = 1) (hX : Small a X) : Small a (Mᴴ * X * M) :=
  fun x => by rw [form_conj, ← nsq_mulVec M hM x]; exact hX _

theorem small_zero (a : ℝ) (ha : 0 ≤ a) : Small a 0 := fun x => by
  rw [form_zero, norm_zero]; exact mul_nonneg ha (nsq_nonneg x)

theorem small_finsum {ι : Type} (t : Finset ι) (a : ι → ℝ) (X : ι → M2) (h : ∀ i ∈ t, Small (a i) (X i)) :
    Small (∑ i ∈ t, a i) (∑ i ∈ t, X i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using small_zero 0 le_rfl
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact small_add (h b (Finset.mem_insert_self b t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem small_trans {a b : ℝ} {X Y Z : M2} (h1 : Small a (X - Y)) (h2 : Small b (Y - Z)) : Small (a + b) (X - Z) := by
  have := small_add h1 h2; rwa [sub_add_sub_cancel] at this

/-- The form on a vector one, c. -/
theorem form_one_c (A : M2) (c : ℂ) :
    form A ![1, c] = A 0 0 + A 0 1 * c + star c * A 1 0 + star c * A 1 1 * c := by
  simp only [form, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one]; ring

theorem nsq_one_unit (c : ℂ) (hc : ‖c‖ = 1) : nsq ![1, c] = 2 := by
  simp only [nsq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_one]
  rw [Complex.normSq_eq_norm_sq, hc]; norm_num

theorem norm_I_one : ‖(Complex.I : ℂ)‖ = 1 := Complex.norm_I

/-- A matrix small in the form has every entry at most twice as large. -/
theorem small_entries {δ : ℝ} {A : M2} (h : Small δ A) (i j : Fin 2) : ‖A i j‖ ≤ 2 * δ := by
  have hδ : 0 ≤ δ := by
    have := h ![1, 0]
    have hn : nsq ![1, 0] = 1 := by simp [nsq, Fin.sum_univ_two]
    rw [hn, mul_one] at this; exact (norm_nonneg _).trans this
  have e00 : form A ![1, 0] = A 0 0 := by rw [form_one_c]; simp
  have e11 : form A ![0, 1] = A 1 1 := by
    simp only [form, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero]; ring
  have n10 : nsq ![1, 0] = 1 := by simp [nsq, Fin.sum_univ_two]
  have n01 : nsq ![0, 1] = 1 := by simp [nsq, Fin.sum_univ_two]
  have hp := h ![1, 1]; have hm := h ![1, -1]; have hi := h ![1, Complex.I]; have hn := h ![1, -Complex.I]
  rw [nsq_one_unit 1 (by simp)] at hp
  rw [nsq_one_unit (-1) (by simp)] at hm
  rw [nsq_one_unit Complex.I Complex.norm_I] at hi
  rw [nsq_one_unit (-Complex.I) (by simp)] at hn
  have k01 : 4 * A 0 1 = form A ![1, 1] - form A ![1, -1] - Complex.I * form A ![1, Complex.I] +
      Complex.I * form A ![1, -Complex.I] := by
    simp only [form_one_c, star_one, star_neg, Complex.star_def, Complex.conj_I]
    linear_combination (2 * A 0 1 - 2 * A 1 0) * Complex.I_mul_I
  have k10 : 4 * A 1 0 = form A ![1, 1] - form A ![1, -1] + Complex.I * form A ![1, Complex.I] -
      Complex.I * form A ![1, -Complex.I] := by
    simp only [form_one_c, star_one, star_neg, Complex.star_def, Complex.conj_I]
    linear_combination (-2 * A 0 1 + 2 * A 1 0) * Complex.I_mul_I
  have bound : ∀ z : ℂ, 4 * z = form A ![1, 1] - form A ![1, -1] - Complex.I * form A ![1, Complex.I] +
      Complex.I * form A ![1, -Complex.I] ∨ 4 * z = form A ![1, 1] - form A ![1, -1] +
      Complex.I * form A ![1, Complex.I] - Complex.I * form A ![1, -Complex.I] → ‖z‖ ≤ 2 * δ := by
    intro z hz
    have h4 : ‖(4 : ℂ) * z‖ ≤ 8 * δ := by
      rcases hz with hz | hz <;> rw [hz]
      · calc ‖form A ![1, 1] - form A ![1, -1] - Complex.I * form A ![1, Complex.I] +
              Complex.I * form A ![1, -Complex.I]‖
            ≤ ‖form A ![1, 1]‖ + ‖form A ![1, -1]‖ + ‖Complex.I * form A ![1, Complex.I]‖ +
              ‖Complex.I * form A ![1, -Complex.I]‖ := by
              refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ δ * 2 + δ * 2 + δ * 2 + δ * 2 := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]; gcongr
          _ = 8 * δ := by ring
      · calc ‖form A ![1, 1] - form A ![1, -1] + Complex.I * form A ![1, Complex.I] -
              Complex.I * form A ![1, -Complex.I]‖
            ≤ ‖form A ![1, 1]‖ + ‖form A ![1, -1]‖ + ‖Complex.I * form A ![1, Complex.I]‖ +
              ‖Complex.I * form A ![1, -Complex.I]‖ := by
              refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
          _ ≤ δ * 2 + δ * 2 + δ * 2 + δ * 2 := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]; gcongr
          _ = 8 * δ := by ring
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h4
    linarith
  fin_cases i <;> fin_cases j
  · have := h ![1, 0]; rw [e00, n10, mul_one] at this; simp only [Fin.zero_eta, Fin.isValue]; linarith
  · exact bound _ (Or.inl k01)
  · exact bound _ (Or.inr k10)
  · have := h ![0, 1]; rw [e11, n01, mul_one] at this; simp only [Fin.mk_one, Fin.isValue]; linarith

/-- Real in the form: the matrix is hermitian. -/
theorem herm_of_form_real {E : M2} (h : ∀ x, (form E x).im = 0) :
    E 1 0 = star (E 0 1) ∧ (E 0 0).im = 0 ∧ (E 1 1).im = 0 := by
  have e00 : form E ![1, 0] = E 0 0 := by rw [form_one_c]; simp
  have e11 : form E ![0, 1] = E 1 1 := by
    simp only [form, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero]; ring
  have hp := h ![1, 1]; have hm := h ![1, -1]; have hi := h ![1, Complex.I]; have hn := h ![1, -Complex.I]
  simp only [form_one_c, star_one, star_neg, Complex.star_def, Complex.conj_I, Complex.add_im, Complex.mul_im,
    Complex.neg_im, Complex.neg_re, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.mul_re] at hp hm hi hn
  have h0 := h ![1, 0]; rw [e00] at h0
  have h1 := h ![0, 1]; rw [e11] at h1
  refine ⟨?_, h0, h1⟩
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; nlinarith
  · simp only [Complex.star_def, Complex.conj_im]; nlinarith

/-! ## 3. A turn whose powers never come back -/

/-- One bound serves every target on the circle. -/
theorem uniform_powers (u : ℂ) (hu : ‖u‖ = 1) (hfree : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ r : ℂ, ‖r‖ = 1 → ∃ k ≤ K, ‖r - u ^ k‖ ≤ η := by
  set θ := Complex.arg u with hθ
  have hu' : Complex.exp (θ * Complex.I) = u := by
    have := Complex.norm_mul_exp_arg_mul_I u; rw [hu, Complex.ofReal_one, one_mul] at this; exact this
  have hirr : Irrational (θ / (2 * Real.pi)) := by
    rintro ⟨p, hp⟩
    apply hfree p.den p.den_pos
    have hθp : θ = 2 * Real.pi * p := by
      rw [hp]; field_simp
    rw [← hu', ← Complex.exp_nat_mul]
    have : (p.den : ℂ) * (θ * Complex.I) = (p.num : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hθp]; push_cast
      have hn : (p.den : ℂ) * (p : ℂ) = (p.num : ℂ) := by
        have := Rat.mul_den_eq_num p; exact_mod_cast (by rw [mul_comm]; exact this)
      linear_combination (2 * Real.pi * Complex.I) * hn
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hdense := dense_addSubgroupClosure_pair_iff.mpr hirr
  have hpi := Real.pi_pos
  set g0 := min η Real.pi with hg0
  have hg0pos : 0 < g0 := lt_min hη hpi
  obtain ⟨g, hgmem, hg⟩ := hdense.exists_between hg0pos
  rcases AddSubgroup.mem_closure_pair.mp hgmem with ⟨m, n, hmn⟩
  simp only [zsmul_eq_mul] at hmn
  have hgη : g < η := lt_of_lt_of_le hg.2 (min_le_left _ _)
  have hgπ : g < Real.pi := lt_of_lt_of_le hg.2 (min_le_right _ _)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hmn
    have hgpos := hg.1
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    · subst hn; simp at hmn; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  -- the step: u ^ d turns by s * g
  set d := m.natAbs with hd
  have hdpos : 0 < d := Int.natAbs_pos.mpr hm0
  obtain ⟨s, hs, hstep⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u ^ d = Complex.exp ((s * g : ℝ) * Complex.I) := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hdm : (d : ℤ) = -m := by rw [hd]; omega
      rw [← hu', ← Complex.exp_nat_mul]
      have : ((d : ℕ) : ℂ) * (θ * Complex.I) = ((-1 * g : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        have hdc : ((d : ℕ) : ℂ) = ((-m : ℤ) : ℂ) := by exact_mod_cast hdm
        rw [hdc]; push_cast
        have hmc : (m : ℂ) * θ + (n : ℂ) * (2 * Real.pi) = (g : ℂ) := by exact_mod_cast hmn
        linear_combination (-Complex.I) * hmc
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hdm : (d : ℤ) = m := by rw [hd]; omega
      rw [← hu', ← Complex.exp_nat_mul]
      have : ((d : ℕ) : ℂ) * (θ * Complex.I) = ((1 * g : ℝ) : ℂ) * Complex.I + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hdc : ((d : ℕ) : ℂ) = ((m : ℤ) : ℂ) := by exact_mod_cast hdm
        rw [hdc]; push_cast
        have hmc : (m : ℂ) * θ + (n : ℂ) * (2 * Real.pi) = (g : ℂ) := by exact_mod_cast hmn
        linear_combination Complex.I * hmc
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨d * ⌈2 * Real.pi / g⌉₊, fun r hr => ?_⟩
  set ρ := Complex.arg r
  have hr' : Complex.exp (ρ * Complex.I) = r := by
    have := Complex.norm_mul_exp_arg_mul_I r; rw [hr, Complex.ofReal_one, one_mul] at this; exact this
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set φ := toIcoMod h2pi 0 (s * ρ) with hφ
  have hφmem := toIcoMod_mem_Ico' h2pi (s * ρ)
  rw [← hφ] at hφmem
  obtain ⟨N, hN⟩ : ∃ N : ℤ, φ = s * ρ + N * (2 * Real.pi) := by
    refine ⟨-toIcoDiv h2pi 0 (s * ρ), ?_⟩
    rw [hφ, ← self_sub_toIcoDiv_zsmul]; simp only [zsmul_eq_mul]; push_cast; ring
  set k := ⌈φ / g⌉₊ with hk
  have hgpos := hg.1
  have hk1 : φ ≤ k * g := by
    have := Nat.le_ceil (φ / g); rwa [div_le_iff₀ hgpos] at this
  have hk2 : (k : ℝ) * g < φ + g := by
    have := Nat.ceil_lt_add_one (div_nonneg hφmem.1 hgpos.le)
    rw [← hk] at this
    have := mul_lt_mul_of_pos_right this hgpos
    rw [add_mul, div_mul_cancel₀ _ hgpos.ne', one_mul] at this; exact this
  refine ⟨d * k, ?_, ?_⟩
  · apply Nat.mul_le_mul_left
    apply Nat.ceil_le_ceil
    exact div_le_div_of_nonneg_right hφmem.2.le hgpos.le
  · rw [pow_mul, hstep, ← Complex.exp_nat_mul, ← hr']
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hρ : ρ = s * φ - s * N * (2 * Real.pi) := by
      rw [hN]; linear_combination (-ρ) * hs2
    have : Complex.exp (ρ * Complex.I) = Complex.exp ((s * φ : ℝ) * Complex.I) := by
      rw [hρ]; push_cast
      rw [show ((s : ℂ) * φ - s * N * (2 * Real.pi)) * Complex.I =
        (s * φ : ℂ) * Complex.I + ((-(s * N) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      rw [Complex.exp_add]
      have hsN : ∃ z : ℤ, (-(s * N) : ℝ) = z := by
        rcases hs with rfl | rfl
        · exact ⟨-N, by push_cast; ring⟩
        · exact ⟨N, by ring⟩
      obtain ⟨z, hz⟩ := hsN
      rw [hz]; push_cast; rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]
    have e : Complex.exp ((s * φ : ℝ) * Complex.I) - Complex.exp ((k : ℂ) * (((s * g : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (((s * g : ℝ) : ℂ) * Complex.I)) *
          (Complex.exp (Complex.I * ((s * (φ - k * g) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e, norm_mul]
    have hn1 : ‖Complex.exp ((k : ℂ) * (((s * g : ℝ) : ℂ) * Complex.I))‖ = 1 := by
      rw [show (k : ℂ) * (((s * g : ℝ) : ℂ) * Complex.I) = ((k * (s * g) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hn1, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hsabs, one_mul, abs_le]
    constructor <;> linarith

/-! ## 4. Turns about the third axis, readings and the coins -/

theorem D_ct (u : ℂ) : (D u)ᴴ = D (star u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]

theorem D_mul (u v : ℂ) : D u * D v = D (u * v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem D_one : D 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D]

theorem star_mul_self_unit (u : ℂ) (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]; norm_num

theorem D_unitary (u : ℂ) (hu : ‖u‖ = 1) : (D u)ᴴ * D u = 1 := by
  rw [D_ct, D_mul, star_mul_self_unit u hu, D_one]

theorem D_unitary' (u : ℂ) (hu : ‖u‖ = 1) : D u * (D u)ᴴ = 1 := by
  rw [D_ct, D_mul, mul_comm, star_mul_self_unit u hu, D_one]

theorem conj_scalar (u : ℂ) (hu : ‖u‖ = 1) (c : ℂ) : (D u)ᴴ * (c • (1 : M2)) * D u = c • (1 : M2) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, D_unitary u hu]

theorem norm_star_unit (u : ℂ) (hu : ‖u‖ = 1) : ‖star u‖ = 1 := by rw [norm_star, hu]

theorem norm_mul_unit (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u * v‖ = 1 := by rw [norm_mul, hu, hv, one_mul]

theorem small_scalar (t δ : ℝ) (ht : |t| ≤ δ) : Small δ (((t : ℝ) : ℂ) • (1 : M2)) := fun x => by
  rw [form_smul, form_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (nsq_nonneg x)]
  exact mul_le_mul_of_nonneg_right ht (nsq_nonneg x)

theorem small_of_PCf {E : M2} (h : PCf E) : Small 1 E := fun x => by
  obtain ⟨him, h0, h1⟩ := h x
  have : form E x = ((form E x).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [this, Complex.norm_real, Real.norm_of_nonneg h0, one_mul]; exact h1

theorem PCf_of_posContraction (E : M2) (h : APFTarget.PosContraction E) : PCf E := by
  obtain ⟨⟨hH, hP⟩, ⟨_, hP1⟩⟩ := h
  intro x
  have hsym : star (form E x) = form E x := by
    have e10 := hH 0 1; have e01 := hH 1 0; have e00 := hH 0 0; have e11 := hH 1 1
    simp only [form, Fin.sum_univ_two, star_add, star_mul', star_star]
    rw [← e10, ← e01, ← e00, ← e11]; ring
  refine ⟨?_, hP x, ?_⟩
  · have := congrArg Complex.im hsym
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  · have h1 := hP1 x
    have e : (∑ i, ∑ j, star (x i) * (1 - E) i j * x j) = form (1 - E) x := rfl
    rw [e, form_sub, form_one, Complex.sub_re, Complex.ofReal_re] at h1; linarith

section Laws

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

theorem sum_ite_w (a b : ℝ) :
    ∑ j, L.w j * (if j = L.j0 then a else b) = L.w L.j0 * a + (1 - L.w L.j0) * b := by
  have h : ∀ j, L.w j * (if j = L.j0 then a else b) = L.w j * b + (if j = L.j0 then L.w j * (a - b) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_mul, L.w_sum,
    Finset.sum_ite_eq' Finset.univ L.j0 (fun j => L.w j * (a - b))]
  simp only [Finset.mem_univ, if_true]; ring

theorem w0_le_one : L.w L.j0 ≤ 1 := L.w0_lt.le

theorem coin_mix (a b : ℝ) (ha : ∀ s, ((a : ℝ) : ℂ) • (1 : M2) ∈ A s) (hb : ∀ s, ((b : ℝ) : ℂ) • (1 : M2) ∈ A s) :
    ∀ s, ((L.w L.j0 * a + (1 - L.w L.j0) * b : ℝ) : ℂ) • (1 : M2) ∈ A s := by
  intro s
  have h := L.turn s (fun j => ((if j = L.j0 then a else b : ℝ) : ℂ) • (1 : M2))
    (fun j => by split_ifs; exacts [ha s, hb s])
  have e : (∑ j, ((L.w j : ℝ) : ℂ) • ((D (L.u j))ᴴ * (((if j = L.j0 then a else b : ℝ) : ℂ) • (1 : M2)) * D (L.u j))) =
      ((L.w L.j0 * a + (1 - L.w L.j0) * b : ℝ) : ℂ) • (1 : M2) := by
    simp_rw [conj_scalar _ (L.u_unit _), smul_smul]
    rw [← Finset.sum_smul, ← sum_ite_w L a b]
    push_cast; rfl
  rwa [e] at h

theorem coin_approx : ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    ∃ c : ℝ, (∀ s, ((c : ℝ) : ℂ) • (1 : M2) ∈ A s) ∧ |x - c| ≤ (max (L.w L.j0) (1 - L.w L.j0)) ^ N := by
  have hw0 := L.w0_pos; have hw1 := L.w0_lt
  intro N
  induction N with
  | zero =>
    intro x hx0 hx1
    refine ⟨0, fun s => by simpa using L.zero_mem s, ?_⟩
    rw [pow_zero, sub_zero, abs_of_nonneg hx0]; exact hx1
  | succ N ih =>
    intro x hx0 hx1
    have hρ0 : L.w L.j0 ≤ max (L.w L.j0) (1 - L.w L.j0) := le_max_left _ _
    have hρ1 : 1 - L.w L.j0 ≤ max (L.w L.j0) (1 - L.w L.j0) := le_max_right _ _
    have hpow : 0 ≤ (max (L.w L.j0) (1 - L.w L.j0)) ^ N := pow_nonneg (le_trans hw0.le hρ0) N
    rcases le_or_gt x (L.w L.j0) with hx | hx
    · obtain ⟨c, hc, hcx⟩ := ih (x / L.w L.j0) (div_nonneg hx0 hw0.le) ((div_le_one hw0).mpr hx)
      refine ⟨L.w L.j0 * c + (1 - L.w L.j0) * 0, coin_mix L c 0 hc (fun s => by simpa using L.zero_mem s), ?_⟩
      have : x - (L.w L.j0 * c + (1 - L.w L.j0) * 0) = L.w L.j0 * (x / L.w L.j0 - c) := by
        field_simp; ring
      rw [this, abs_mul, abs_of_pos hw0, pow_succ]
      calc L.w L.j0 * |x / L.w L.j0 - c| ≤ L.w L.j0 * (max (L.w L.j0) (1 - L.w L.j0)) ^ N :=
            mul_le_mul_of_nonneg_left hcx hw0.le
        _ ≤ (max (L.w L.j0) (1 - L.w L.j0)) ^ N * max (L.w L.j0) (1 - L.w L.j0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρ0 hpow
    · have h1w : 0 < 1 - L.w L.j0 := by linarith
      obtain ⟨c, hc, hcx⟩ := ih ((x - L.w L.j0) / (1 - L.w L.j0)) (div_nonneg (by linarith) h1w.le)
        ((div_le_one h1w).mpr (by linarith))
      refine ⟨L.w L.j0 * 1 + (1 - L.w L.j0) * c, coin_mix L 1 c (fun s => by simpa using L.one_mem s) hc, ?_⟩
      have : x - (L.w L.j0 * 1 + (1 - L.w L.j0) * c) = (1 - L.w L.j0) * ((x - L.w L.j0) / (1 - L.w L.j0) - c) := by
        field_simp; ring
      rw [this, abs_mul, abs_of_pos h1w, pow_succ]
      calc (1 - L.w L.j0) * |(x - L.w L.j0) / (1 - L.w L.j0) - c| ≤ (1 - L.w L.j0) * (max (L.w L.j0) (1 - L.w L.j0)) ^ N :=
            mul_le_mul_of_nonneg_left hcx h1w.le
        _ ≤ (max (L.w L.j0) (1 - L.w L.j0)) ^ N * max (L.w L.j0) (1 - L.w L.j0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρ1 hpow

/-- The coins give every multiple of one between nought and one, in every set. -/
theorem coin_all (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ s, ((x : ℝ) : ℂ) • (1 : M2) ∈ A s := by
  intro s
  apply L.closed
  intro δ hδ
  have hρ : max (L.w L.j0) (1 - L.w L.j0) < 1 := max_lt L.w0_lt (by linarith [L.w0_pos])
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hρ
  obtain ⟨c, hc, hcx⟩ := coin_approx L N x hx0 hx1
  refine ⟨((c : ℝ) : ℂ) • (1 : M2), hc s, ?_⟩
  have e : ((c : ℝ) : ℂ) • (1 : M2) - ((x : ℝ) : ℂ) • (1 : M2) = ((c - x : ℝ) : ℂ) • (1 : M2) := by
    rw [← sub_smul]; push_cast; rfl
  rw [e]
  exact small_scalar _ _ (by rw [abs_sub_comm]; linarith)

end Laws

/-! ## 5. Every set is closed under every turn about the third axis -/

theorem G_shift (X : M2) (u r : ℂ) (hu : ‖u‖ = 1) :
    (D u)ᴴ * ((D (r * star u))ᴴ * X * D (r * star u)) * D u = (D r)ᴴ * X * D r := by
  have h : D (r * star u) * D u = D r := by rw [D_mul, mul_assoc, star_mul_self_unit u hu, mul_one]
  calc (D u)ᴴ * ((D (r * star u))ᴴ * X * D (r * star u)) * D u
      = (D (r * star u) * D u)ᴴ * X * (D (r * star u) * D u) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (D r)ᴴ * X * D r := by rw [h]

theorem G_near (X : M2) (hX : Small 1 X) (q : ℂ) (hq : ‖q‖ = 1) :
    Small (2 * ‖q - 1‖) ((D q)ᴴ * X * D q - X) := fun x => by
  have hsq := star_mul_self_unit q hq
  have key : form ((D q)ᴴ * X * D q - X) x =
      star (x 0) * X 0 1 * x 1 * (q - 1) + star (x 1) * X 1 0 * x 0 * (star q - 1) := by
    rw [form_sub, form_conj]
    simp only [form, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      star_add, star_mul', star_zero, star_one, zero_mul, add_zero, zero_add, one_mul]
    linear_combination (star (x 1) * X 1 1 * x 1) * hsq
  have e01 := small_entries hX 0 1
  have e10 := small_entries hX 1 0
  have hnsq : nsq x = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simp only [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  rw [key, hnsq]
  have hqs : ‖star q - 1‖ = ‖q - 1‖ := by
    rw [← norm_star, star_sub, star_star, star_one]
  calc ‖star (x 0) * X 0 1 * x 1 * (q - 1) + star (x 1) * X 1 0 * x 0 * (star q - 1)‖
      ≤ ‖x 0‖ * ‖X 0 1‖ * ‖x 1‖ * ‖q - 1‖ + ‖x 1‖ * ‖X 1 0‖ * ‖x 0‖ * ‖q - 1‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_mul, norm_mul, norm_mul, norm_star, hqs]
    _ ≤ ‖x 0‖ * (2 * 1) * ‖x 1‖ * ‖q - 1‖ + ‖x 1‖ * (2 * 1) * ‖x 0‖ * ‖q - 1‖ := by gcongr
    _ = 2 * ‖q - 1‖ * (2 * ‖x 0‖ * ‖x 1‖) := by ring
    _ ≤ 2 * ‖q - 1‖ * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

section Laws

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

theorem attempt (s : S) (X : M2) (β : ℝ)
    (hfall : ∀ r : ℂ, ‖r‖ = 1 → ∃ F ∈ A s, Small β (F - (D r)ᴴ * X * D r)) :
    ∀ (k : ℕ) (δg : ℝ) (r : ℂ), ‖r‖ = 1 →
      (∃ F ∈ A s, Small δg (F - (D (r * star (L.u L.j0) ^ k))ᴴ * X * D (r * star (L.u L.j0) ^ k))) →
      ∃ F ∈ A s, Small (L.w L.j0 ^ k * δg + (1 - L.w L.j0 ^ k) * β) (F - (D r)ᴴ * X * D r) := by
  intro k
  induction k with
  | zero =>
    intro δg r _ hgood
    simpa using hgood
  | succ k ih =>
    intro δg r hr hgood
    have hu0 := L.u_unit L.j0
    have hr' : ‖r * star (L.u L.j0)‖ = 1 := norm_mul_unit _ _ hr (norm_star_unit _ hu0)
    have hgood' : ∃ F ∈ A s, Small δg (F - (D (r * star (L.u L.j0) * star (L.u L.j0) ^ k))ᴴ * X *
        D (r * star (L.u L.j0) * star (L.u L.j0) ^ k)) := by
      have e : r * star (L.u L.j0) * star (L.u L.j0) ^ k = r * star (L.u L.j0) ^ (k + 1) := by ring
      rw [e]; exact hgood
    have h0 := ih δg (r * star (L.u L.j0)) hr' hgood'
    set e0 := L.w L.j0 ^ k * δg + (1 - L.w L.j0 ^ k) * β with he0
    have hex : ∀ j, ∃ F ∈ A s, Small (if j = L.j0 then e0 else β)
        (F - (D (r * star (L.u j)))ᴴ * X * D (r * star (L.u j))) := by
      intro j
      split_ifs with hj
      · subst hj; exact h0
      · exact hfall _ (norm_mul_unit _ _ hr (norm_star_unit _ (L.u_unit j)))
    choose F hFA hFs using hex
    refine ⟨_, L.turn s F hFA, ?_⟩
    have ediff : (∑ j, ((L.w j : ℝ) : ℂ) • ((D (L.u j))ᴴ * F j * D (L.u j))) - (D r)ᴴ * X * D r =
        ∑ j, ((L.w j : ℝ) : ℂ) • ((D (L.u j))ᴴ * (F j - (D (r * star (L.u j)))ᴴ * X * D (r * star (L.u j))) *
          D (L.u j)) := by
      have hs : ∀ j, (D (L.u j))ᴴ * (F j - (D (r * star (L.u j)))ᴴ * X * D (r * star (L.u j))) * D (L.u j) =
          (D (L.u j))ᴴ * F j * D (L.u j) - (D r)ᴴ * X * D r := by
        intro j
        rw [Matrix.mul_sub, Matrix.sub_mul, ← G_shift X (L.u j) r (L.u_unit j)]
      simp_rw [hs, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hw : (∑ j, ((L.w j : ℝ) : ℂ)) = 1 := by exact_mod_cast L.w_sum
      rw [hw, one_smul]
    rw [ediff]
    have hsm := small_finsum Finset.univ (fun j => L.w j * (if j = L.j0 then e0 else β)) _
      (fun j _ => small_smul (L.w j) (L.w_nonneg j) (small_conj (D (L.u j)) (D_unitary _ (L.u_unit j)) (hFs j)))
    refine small_mono hsm (le_of_eq ?_)
    rw [sum_ite_w L e0 β, he0]; ring

/-- Every set is closed under every turn about the third axis. -/
theorem diag_inv (s : S) (X : M2) (hX : X ∈ A s) (r : ℂ) (hr : ‖r‖ = 1) : (D r)ᴴ * X * D r ∈ A s := by
  apply L.closed
  intro δ hδ
  have hu0 := L.u_unit L.j0
  have hw0 := L.w0_pos
  obtain ⟨K, hK⟩ := uniform_powers (L.u L.j0) hu0 (L.u0_free) (δ / 4) (by linarith)
  set c := L.w L.j0 ^ K with hc
  have hc0 : 0 < c := pow_pos hw0 K
  have hc1 : c ≤ 1 := pow_le_one₀ hw0.le (w0_le_one L)
  have hXs := L.bnd s X hX
  have retry : ∀ m : ℕ, ∀ r' : ℂ, ‖r'‖ = 1 →
      ∃ F ∈ A s, Small (2 * (δ / 4) + (1 - c) ^ m) (F - (D r')ᴴ * X * D r') := by
    intro m
    induction m with
    | zero =>
      intro r' hr'
      refine ⟨0, L.zero_mem s, ?_⟩
      rw [zero_sub]
      exact small_mono (small_neg (small_conj _ (D_unitary r' hr') hXs)) (by rw [pow_zero]; linarith)
    | succ m ih =>
      intro r' hr'
      obtain ⟨k, hkK, hk⟩ := hK r' hr'
      have hq : ‖r' * star (L.u L.j0) ^ k‖ = 1 := by
        rw [norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one, hr']
      have hq1 : ‖r' * star (L.u L.j0) ^ k - 1‖ = ‖r' - L.u L.j0 ^ k‖ := by
        have : r' * star (L.u L.j0) ^ k - 1 = (r' - L.u L.j0 ^ k) * star (L.u L.j0) ^ k := by
          have h1 : L.u L.j0 ^ k * star (L.u L.j0) ^ k = 1 := by
            rw [← mul_pow, mul_comm, star_mul_self_unit _ hu0, one_pow]
          linear_combination (1 : ℂ) * h1
        rw [this, norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one]
      have hgood : ∃ F ∈ A s, Small (2 * (δ / 4))
          (F - (D (r' * star (L.u L.j0) ^ k))ᴴ * X * D (r' * star (L.u L.j0) ^ k)) := by
        refine ⟨X, hX, small_sub_comm (small_mono (G_near X hXs _ hq) ?_)⟩
        rw [hq1]; linarith
      obtain ⟨F, hF, hFs⟩ := attempt L s X _ ih k _ r' hr' hgood
      refine ⟨F, hF, small_mono hFs ?_⟩
      have hwk : c ≤ L.w L.j0 ^ k := pow_le_pow_of_le_one hw0.le (w0_le_one L) hkK
      have hwk1 : L.w L.j0 ^ k ≤ 1 := pow_le_one₀ hw0.le (w0_le_one L)
      have hpm : 0 ≤ (1 - c) ^ m := pow_nonneg (by linarith) m
      rw [pow_succ]
      nlinarith
  have hlt : 1 - c < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) (show 1 - c < 1 from hlt)
  obtain ⟨F, hF, hFs⟩ := retry m r hr
  exact ⟨F, hF, small_mono hFs (by linarith)⟩

end Laws

/-! ## 6. Readings along the second axis, turned to any direction -/

theorem Py_conj (v r : ℂ) (hr : ‖r‖ = 1) : (D r)ᴴ * Py v * D r = Py (v * r) := by
  have h := star_mul_self_unit r hr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Py, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, star_mul']
  · ring
  · ring
  · have h3 : (starRingEnd ℂ) r * r = 1 := h
    linear_combination (1 / 2 : ℂ) * h3

theorem PCf_conj {E : M2} (hE : PCf E) (M : M2) (hM : Mᴴ * M = 1) : PCf (Mᴴ * E * M) := fun x => by
  rw [form_conj, ← nsq_mulVec M hM x]; exact hE _

section Laws

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

/-- Every reading along the second axis, turned to any direction, with weights between nought and one. -/
theorem reading_any (s : S) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (v : ℂ) (hv : ‖v‖ = 1) :
    ((a : ℝ) : ℂ) • Py v + ((b : ℝ) : ℂ) • Py (-v) ∈ A s := by
  have h := L.read s a b (coin_all L a ha0 ha1) (coin_all L b hb0 hb1)
  have hr : ‖v * star (L.yv s)‖ = 1 := norm_mul_unit _ _ hv (norm_star_unit _ (L.yv_unit s))
  have h2 := diag_inv L s _ h _ hr
  have e1 : L.yv s * (v * star (L.yv s)) = v := by
    rw [mul_comm v, ← mul_assoc, mul_comm (L.yv s), star_mul_self_unit _ (L.yv_unit s), one_mul]
  have e : (D (v * star (L.yv s)))ᴴ * (((a : ℝ) : ℂ) • Py (L.yv s) + ((b : ℝ) : ℂ) • Py (-(L.yv s))) *
      D (v * star (L.yv s)) = ((a : ℝ) : ℂ) • Py v + ((b : ℝ) : ℂ) • Py (-v) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Py_conj _ _ hr, Py_conj _ _ hr, e1, neg_mul, e1]
  rwa [e] at h2

end Laws

/-! ## 7. A balanced quarter turn brings a matrix real in the form to a reading -/

theorem m2_ext {M N : M2} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0)
    (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem balance (Q : M2) (hQ : Qᴴ * Q = 1) (h00 : Complex.normSq (Q 0 0) = 1 / 2)
    (h01 : Complex.normSq (Q 0 1) = 1 / 2) (E : M2) (hE : PCf E) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ (a c : ℝ) (v : ℂ), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ ‖v‖ = 1 ∧
      Q * (D b * E * (D b)ᴴ) * Qᴴ = ((a : ℝ) : ℂ) • Py v + ((c : ℝ) : ℂ) • Py (-v) := by
  obtain ⟨hE10, _, _⟩ := herm_of_form_real (fun x => (hE x).1)
  have hQe : ∀ i j, (Qᴴ * Q) i j = (1 : M2) i j := fun i j => by rw [hQ]
  have q00 := hQe 0 0; have q01 := hQe 0 1; have q11 := hQe 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at q00 q01 q11
  have c00 : star (Q 0 0) * Q 0 0 = (1 / 2 : ℂ) := by
    have := Complex.normSq_eq_conj_mul_self (z := Q 0 0); rw [h00] at this
    rw [Complex.star_def, ← this]; push_cast; ring
  have c01 : star (Q 0 1) * Q 0 1 = (1 / 2 : ℂ) := by
    have := Complex.normSq_eq_conj_mul_self (z := Q 0 1); rw [h01] at this
    rw [Complex.star_def, ← this]; push_cast; ring
  have c10 : star (Q 1 0) * Q 1 0 = (1 / 2 : ℂ) := by linear_combination q00 - c00
  have c11 : star (Q 1 1) * Q 1 1 = (1 / 2 : ℂ) := by linear_combination q11 - c01
  set κ := Q 0 0 * star (Q 0 1) * E 0 1 with hκ
  obtain ⟨b, hb, hT⟩ : ∃ b : ℂ, ‖b‖ = 1 ∧ κ * star b + star (κ * star b) = 0 := by
    by_cases hk : κ = 0
    · exact ⟨1, by simp, by rw [hk]; simp⟩
    · have hkn : (‖κ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
      refine ⟨Complex.I * κ / ‖κ‖, ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hk)]
      · have e1 : κ * star (Complex.I * κ / ((‖κ‖ : ℝ) : ℂ)) = -Complex.I * ((‖κ‖ : ℝ) : ℂ) := by
          rw [star_div₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
          rw [show κ * (-Complex.I * (starRingEnd ℂ) κ / ((‖κ‖ : ℝ) : ℂ)) =
            -Complex.I * (κ * (starRingEnd ℂ) κ) / ((‖κ‖ : ℝ) : ℂ) by ring]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; field_simp; push_cast; ring
        rw [e1, star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  have hbb : star b * b = 1 := star_mul_self_unit b hb
  set G := Q * (D b * E * (D b)ᴴ) * Qᴴ with hG
  have hPG : PCf G := by
    have h1 := PCf_conj (PCf_conj hE (D b)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact D_unitary' b hb)) Qᴴ
      (conjTranspose_unitary Q hQ)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
    rw [hG]; exact h1
  obtain ⟨hG10, hG00, hG11⟩ := herm_of_form_real (fun x => (hPG x).1)
  have hdiag : G 0 0 = G 1 1 := by
    have e00 : G 0 0 = Q 0 0 * E 0 0 * star (Q 0 0) + Q 0 0 * (E 0 1 * star b) * star (Q 0 1) +
        Q 0 1 * (b * E 1 0) * star (Q 0 0) + Q 0 1 * (b * E 1 1 * star b) * star (Q 0 1) := by
      rw [hG]; simp [Matrix.mul_apply, Fin.sum_univ_two, D, Matrix.conjTranspose_apply, Matrix.vecMul,
        dotProduct]; ring
    have e11 : G 1 1 = Q 1 0 * E 0 0 * star (Q 1 0) + Q 1 0 * (E 0 1 * star b) * star (Q 1 1) +
        Q 1 1 * (b * E 1 0) * star (Q 1 0) + Q 1 1 * (b * E 1 1 * star b) * star (Q 1 1) := by
      rw [hG]; simp [Matrix.mul_apply, Fin.sum_univ_two, D, Matrix.conjTranspose_apply, Matrix.vecMul,
        dotProduct]; ring
    rw [e00, e11, hE10]
    have hq' : Q 0 0 * star (Q 0 1) + Q 1 0 * star (Q 1 1) = 0 := by
      have := congrArg star q01; simp only [star_add, star_mul', star_star, star_zero] at this
      linear_combination this
    have hT' : κ * star b + star (κ * star b) = 0 := hT
    simp only [hκ, star_mul', star_star] at hT'
    linear_combination (E 0 0) * (c00 - c10) + (b * E 1 1 * star b) * (c01 - c11) -
      (E 0 1 * star b) * hq' - (b * star (E 0 1)) * q01 + 2 * hT'
  set t := (G 0 0).re with ht
  have hGt : G 0 0 = (t : ℂ) := Complex.ext rfl (by simp [hG00])
  have hGt' : G 1 1 = (t : ℂ) := by rw [← hdiag, hGt]
  set z := G 0 1 with hz
  have hf : ∀ w : ℂ, form G ![1, w] = (t : ℂ) + z * w + star w * star z + star w * t * w := by
    intro w; rw [form_one_c, hGt, hGt', hG10]
  by_cases hz0 : z = 0
  · have h1 := hPG ![1, 0]
    have hn : nsq ![1, 0] = 1 := by simp [nsq, Fin.sum_univ_two]
    have hf0 : form G ![1, 0] = (t : ℂ) := by rw [hf 0]; simp
    rw [hf0, hn, Complex.ofReal_re] at h1
    obtain ⟨_, h1a, h1b⟩ := h1
    refine ⟨b, hb, t, t, 1, h1a, h1b, h1a, h1b, by simp, ?_⟩
    show G = _
    refine m2_ext ?_ ?_ ?_ ?_
    · rw [hGt]; simp [Py]; ring
    · show z = _; rw [hz0]; simp [Py]; ring
    · rw [hG10, hz0]; simp [Py]; ring
    · rw [hGt']; simp [Py]; ring
  · have hzn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hzc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    set w := star z / ((‖z‖ : ℝ) : ℂ) with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hzn]
    have hwn' : ‖-w‖ = 1 := by rw [norm_neg, hwn]
    have hsw : star w * w = 1 := star_mul_self_unit w hwn
    have hzw : z * w = ((‖z‖ : ℝ) : ℂ) := by
      rw [hw, mul_div_assoc', hzz]; field_simp; push_cast; ring
    have hp := hPG ![1, w]; have hm := hPG ![1, -w]
    rw [nsq_one_unit _ hwn] at hp; rw [nsq_one_unit _ hwn'] at hm
    have fp : form G ![1, w] = ((2 * t + 2 * ‖z‖ : ℝ) : ℂ) := by
      rw [hf]
      have : star w * star z = star (z * w) := by rw [star_mul']; ring
      rw [this, hzw, show star w * (t : ℂ) * w = (t : ℂ) * (star w * w) by ring, hsw]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have fm : form G ![1, -w] = ((2 * t - 2 * ‖z‖ : ℝ) : ℂ) := by
      rw [hf]
      have : star (-w) * star z = -star (z * w) := by rw [star_neg, star_mul']; ring
      rw [this, mul_neg, hzw, show star (-w) * (t : ℂ) * -w = (t : ℂ) * (star w * w) by rw [star_neg]; ring, hsw]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [fp, Complex.ofReal_re] at hp
    rw [fm, Complex.ofReal_re] at hm
    refine ⟨b, hb, t + ‖z‖, t - ‖z‖, z / ((‖z‖ : ℝ) : ℂ), by linarith [hp.2.1], by linarith [hp.2.2],
      by linarith [hm.2.1], by linarith [hm.2.2], ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hzn]
    · show G = _
      refine m2_ext ?_ ?_ ?_ ?_
      · rw [hGt]; simp [Py]; ring
      · show z = _; simp [Py]; field_simp; ring
      · rw [hG10]; simp [Py, Complex.conj_ofReal]; field_simp; ring
      · rw [hGt']; simp [Py]; ring

/-! ## 8. Every positive contraction is in every set -/

theorem unit_sandwich (U Q X : M2) (hU : Uᴴ * U = 1) (hQ : Qᴴ * Q = 1) :
    (U * Q)ᴴ * (U * (Q * X * Qᴴ) * Uᴴ) * (U * Q) = X := by
  rw [Matrix.conjTranspose_mul]
  calc Qᴴ * Uᴴ * (U * (Q * X * Qᴴ) * Uᴴ) * (U * Q) = Qᴴ * (Uᴴ * U) * (Q * X * Qᴴ) * (Uᴴ * U) * Q := by
        simp only [Matrix.mul_assoc]
    _ = Qᴴ * Q * X * (Qᴴ * Q) := by rw [hU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = X := by rw [hQ, Matrix.one_mul, Matrix.mul_one]

theorem unit_back (U X : M2) (hU : Uᴴ * U = 1) : Uᴴ * (U * X * Uᴴ) * U = X := by
  calc Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]

section Laws

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

theorem q_le_one (s : S) : L.q ≤ 1 := by
  obtain ⟨Q, -, -, -, m, wS, α, sS, m', wM, γ, sM, hwS, hwM, hq, hsum, -, -, -⟩ := L.quarter s
  have : 0 ≤ ∑ j, wM j := Finset.sum_nonneg (fun j _ => hwM j)
  linarith

/-- With m tries of the quarter-turn instrument, every matrix real in the form, between nought and the vector's
size, is nearer than the m-th power of one less the least chance of success, in every set. -/
theorem retry (m : ℕ) : ∀ (E : M2), PCf E → ∀ s, ∃ F ∈ A s, Small ((1 - L.q) ^ m) (F - E) := by
  induction m with
  | zero =>
    intro E hE s
    refine ⟨0, L.zero_mem s, ?_⟩
    rw [pow_zero, zero_sub]; exact small_neg (small_of_PCf hE)
  | succ m ih =>
    intro E hE s
    obtain ⟨Q, hQ, h00, h01, m₁, wS, α, sS, m', wM, γ, sM, hwS, hwM, hq, hsum, hα, hγ, hcomb⟩ := L.quarter s
    obtain ⟨b, hb, a, c, v, ha0, ha1, hc0, hc1, hv, hR⟩ := balance Q hQ h00 h01 E hE
    have hE1P : PCf (D b * E * (D b)ᴴ) := by
      have := PCf_conj hE (D b)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact D_unitary' b hb)
      rwa [Matrix.conjTranspose_conjTranspose] at this
    have hRA : ∀ t, ((a : ℝ) : ℂ) • Py v + ((c : ℝ) : ℂ) • Py (-v) ∈ A t :=
      fun t => reading_any L t a c ha0 ha1 hc0 hc1 v hv
    set E1 := D b * E * (D b)ᴴ with hE1
    set R := ((a : ℝ) : ℂ) • Py v + ((c : ℝ) : ℂ) • Py (-v) with hRdef
    let FS : Fin m₁ → M2 := fun j => (D (star (α j)))ᴴ * R * D (star (α j))
    have hFSA : ∀ j, FS j ∈ A (sS j) := fun j => diag_inv L _ _ (hRA _) _ (norm_star_unit _ (hα j))
    have hFSe : ∀ j, (D (α j) * Q)ᴴ * FS j * (D (α j) * Q) = E1 := by
      intro j
      show (D (α j) * Q)ᴴ * ((D (star (α j)))ᴴ * R * D (star (α j))) * (D (α j) * Q) = E1
      rw [D_ct (star (α j)), star_star, ← D_ct, ← hR]
      exact unit_sandwich _ _ _ (D_unitary _ (hα j)) hQ
    have hMP : ∀ j, PCf ((D (γ j))ᴴᴴ * E1 * (D (γ j))ᴴ) :=
      fun j => PCf_conj hE1P _ (conjTranspose_unitary _ (D_unitary _ (hγ j)))
    choose FM hFMA hFMs using fun j => ih _ (hMP j) (sM j)
    have hFcA := hcomb FS FM hFSA hFMA
    set Fc := ∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q)ᴴ * FS j * (D (α j) * Q)) +
      ∑ j, ((wM j : ℝ) : ℂ) • ((D (γ j))ᴴ * FM j * D (γ j)) with hFc
    have hX : ∀ j, (D (γ j))ᴴ * (FM j - (D (γ j))ᴴᴴ * E1 * (D (γ j))ᴴ) * D (γ j) =
        (D (γ j))ᴴ * FM j * D (γ j) - E1 := by
      intro j
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
        unit_back _ _ (D_unitary _ (hγ j))]
    have hdiff : Fc - E1 = ∑ j, ((wM j : ℝ) : ℂ) •
        ((D (γ j))ᴴ * (FM j - (D (γ j))ᴴᴴ * E1 * (D (γ j))ᴴ) * D (γ j)) := by
      simp_rw [hX, smul_sub, Finset.sum_sub_distrib]
      rw [hFc]
      simp_rw [hFSe]
      rw [← Finset.sum_smul, ← Finset.sum_smul]
      have hc : ∑ j, ((wS j : ℝ) : ℂ) = 1 - ∑ j, ((wM j : ℝ) : ℂ) := by
        have h' : ∑ j, wS j = 1 - ∑ j, wM j := by linarith
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, h']; push_cast; ring
      rw [hc, sub_smul, one_smul]; abel
    have hsmall : Small (∑ j, wM j * (1 - L.q) ^ m) (Fc - E1) := by
      rw [hdiff]
      exact small_finsum _ _ _ (fun j _ => small_smul (wM j) (hwM j)
        (small_conj (D (γ j)) (D_unitary _ (hγ j)) (hFMs j)))
    have hq1 := q_le_one L s
    have hbound : ∑ j, wM j * (1 - L.q) ^ m ≤ (1 - L.q) ^ (m + 1) := by
      rw [← Finset.sum_mul, pow_succ, mul_comm ((1 - L.q) ^ m)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    refine ⟨(D b)ᴴ * Fc * D b, diag_inv L s Fc hFcA b hb, ?_⟩
    have hEb : (D b)ᴴ * E1 * D b = E := unit_back _ _ (D_unitary b hb)
    have := small_conj (D b) (D_unitary b hb) (small_mono hsmall hbound)
    rwa [Matrix.mul_sub, Matrix.sub_mul, hEb] at this

/-- Every matrix real in the form, between nought and the vector's size, is in every set. -/
theorem every_effect_in_every_set (E : M2) (hE : PCf E) (s : S) : E ∈ A s := by
  apply L.closed
  intro δ hδ
  have hq1 := q_le_one L s
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by linarith [L.q_pos] : 1 - L.q < 1)
  obtain ⟨F, hF, hs⟩ := retry L m E hE s
  exact ⟨F, hF, small_mono hs hm.le⟩

/-- Every positive contraction is in every set. -/
theorem every_positive_contraction_in_every_set (E : M2) (h : APFTarget.PosContraction E) (s : S) : E ∈ A s :=
  every_effect_in_every_set L E (PCf_of_posContraction E h) s

end Laws

end APFSib.Steering
