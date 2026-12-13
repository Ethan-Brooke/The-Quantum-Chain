/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_on_tallies_a_reading_of_two_rings_is_a_function_of_their_ratio_exactly_when_blind_to_every_common_factor_whole_scale_and_units_are_not_enough
title: K2 on tallies: a reading of two rings is a function of their ratio exactly when it is blind to every common
 factor; blindness to a whole scale and the units is not enough
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 10:14 ("finish your todo list"), item M4: MSG builder 330 §3, "not covered:
 that every reading of two rings is a function of their ratio". Used: this packet's first theorem file.
status: PROVED (standard axioms). No definitions.
statement: in words. On two rings, numbers that are not nought.
 1. A number and the same number times a nonzero factor have the same ratio; two numbers of the same ratio are
    multiples of one number.
 2. A reading is a function of the ratio exactly when it is blind to every nonzero common Gaussian factor.
 3. The control: whether five divides the first ring's size an odd number of times is blind to every nonzero whole
    scale and to the four units, but (1, 1) and (2 + i)(1, 1) have the same ratio and it tells them apart.
 4. K2's ratio reading readQ of two rings is a function of their ratio.
note: What it shows. MSG 330 §3's gap closes for K2's readings: they are blind to every common Gaussian factor by
 their form (readZ of c x is the size of c times readZ of x), so they read the ratio. It does not close for an
 arbitrary reading from what is ruled: R 181 gives blindness to a common whole scale, the common knock comes from
 record 153 and Sib 401, and (3) shows those two do not give a function of the ratio. A reading of the whole up to
 every Gaussian factor would need its own ground.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesSsRawFormReadAsTalliesARingsTwoSidesAsOneGaussianNumberMovesAndRunsOnSTheSameRatioAndAControlReadingOfFivesInTheFirstSize
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFSib.K2OnTallies

open Matrix

/-- A nonzero number and the same number times a nonzero factor have the same ratio. -/
theorem same_ratio_of_smul (c : GaussianInt) (x : Fin 2 → GaussianInt) : SameRatio x (c • x) := by
  simp only [SameRatio, Pi.smul_apply, smul_eq_mul]; ring

theorem smul_ne_zero' {c : GaussianInt} (hc : c ≠ 0) {x : Fin 2 → GaussianInt} (hx : x ≠ 0) : c • x ≠ 0 := by
  intro h
  apply hx
  funext k
  have := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hc

/-- Two nonzero numbers of the same ratio are factors of one number: some nonzero c and d give c x = d y. -/
theorem same_ratio_gives_common_multiples (x y : Fin 2 → GaussianInt) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : SameRatio x y) : ∃ c d : GaussianInt, c ≠ 0 ∧ d ≠ 0 ∧ c • x = d • y := by
  unfold SameRatio at h
  by_cases h1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; funext k; fin_cases k <;> simp [h0, h1]
    have hy1 : y 1 = 0 := by
      rw [h1, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left hx0
    have hy0 : y 0 ≠ 0 := by
      intro h0; apply hy; funext k; fin_cases k <;> simp [h0, hy1]
    refine ⟨y 0, x 0, hy0, hx0, funext fun k => ?_⟩
    fin_cases k
    · show y 0 * x 0 = x 0 * y 0; ring
    · show y 0 * x 1 = x 0 * y 1; rw [h1, hy1]; ring
  · have hy1 : y 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h
      exact h1 ((mul_eq_zero.mp h.symm).resolve_left (by
        intro hy0; apply hy; funext k; fin_cases k <;> simp [hy0, h0]))
    refine ⟨y 1, x 1, hy1, h1, funext fun k => ?_⟩
    fin_cases k
    · show y 1 * x 0 = x 1 * y 0; linear_combination h
    · show y 1 * x 1 = x 1 * y 1; ring

/-- **A reading of two rings is a function of their ratio exactly when it is blind to every nonzero common
factor** (on numbers that are not nought). -/
theorem a_reading_is_a_function_of_the_ratio_iff_blind_to_every_factor {α : Type*}
    (f : (Fin 2 → GaussianInt) → α) :
    (∀ c : GaussianInt, c ≠ 0 → ∀ x, x ≠ 0 → f (c • x) = f x) ↔
      ∀ x y, x ≠ 0 → y ≠ 0 → SameRatio x y → f x = f y := by
  constructor
  · intro hf x y hx hy h
    obtain ⟨c, d, hc, hd, e⟩ := same_ratio_gives_common_multiples x y hx hy h
    rw [← hf c hc x hx, e, hf d hd y hy]
  · intro hf c hc x hx
    exact (hf x (c • x) hx (smul_ne_zero' hc hx) (same_ratio_of_smul c x)).symm

theorem factorization_five_sq_mul (m N : ℕ) (hm : m ≠ 0) :
    (m * m * N).factorization 5 % 2 = N.factorization 5 % 2 := by
  by_cases hN : N = 0
  · simp [hN]
  · rw [Nat.factorization_mul (mul_ne_zero hm hm) hN, Nat.factorization_mul hm hm]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

/-- **The control.** Whether five divides the first ring's size an odd number of times is blind to a common whole
scale and to the four units, but it is no function of the ratio. -/
theorem blind_to_whole_scale_and_units_is_not_enough :
    (∀ m : ℤ, m ≠ 0 → ∀ x, fivesInTheFirstSize ((m : GaussianInt) • x) = fivesInTheFirstSize x) ∧
    (∀ u : GaussianInt, star u * u = 1 → ∀ x, fivesInTheFirstSize (u • x) = fivesInTheFirstSize x) ∧
    SameRatio ![1, 1] ((⟨2, 1⟩ : GaussianInt) • ![1, 1]) ∧
    fivesInTheFirstSize ![1, 1] ≠ fivesInTheFirstSize ((⟨2, 1⟩ : GaussianInt) • ![1, 1]) := by
  refine ⟨fun m hm x => ?_, fun u hu x => ?_, same_ratio_of_smul _ _, ?_⟩
  · simp only [fivesInTheFirstSize, Pi.smul_apply, smul_eq_mul, Zsqrtd.norm_mul, Zsqrtd.norm_intCast,
      Int.natAbs_mul]
    exact factorization_five_sq_mul _ _ (Int.natAbs_ne_zero.mpr hm)
  · have hn : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at this
      have hs : (star u).norm = u.norm := by simp [Zsqrtd.norm_def]
      rw [hs] at this
      nlinarith [GaussianInt.norm_nonneg u]
    simp [fivesInTheFirstSize, Zsqrtd.norm_mul, hn]
  · have h5 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self Nat.prime_five
    have hl : fivesInTheFirstSize ![1, 1] = 0 := by simp [fivesInTheFirstSize]
    have hr : fivesInTheFirstSize ((⟨2, 1⟩ : GaussianInt) • ![1, 1]) = 1 := by
      simp only [fivesInTheFirstSize, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
      have : (⟨2, 1⟩ : GaussianInt).norm.natAbs = 5 := by decide
      rw [this, h5]
    rw [hl, hr]; decide

/-- **K2's ratio reading of two rings is a function of their ratio.** -/
theorem K2s_ratio_reading_of_two_rings_is_a_function_of_their_ratio (E : Matrix (Fin 2) (Fin 2) GaussianInt)
    (x y : Fin 2 → GaussianInt) (hx : x ≠ 0) (hy : y ≠ 0) (h : SameRatio x y) : readQ x E = readQ y E :=
  (a_reading_is_a_function_of_the_ratio_iff_blind_to_every_factor (fun z => readQ z E)).mp
    (fun c hc z _ => the_ratio_reading_is_blind_to_a_common_factor c hc z E) x y hx hy h

end APFSib.K2OnTallies
