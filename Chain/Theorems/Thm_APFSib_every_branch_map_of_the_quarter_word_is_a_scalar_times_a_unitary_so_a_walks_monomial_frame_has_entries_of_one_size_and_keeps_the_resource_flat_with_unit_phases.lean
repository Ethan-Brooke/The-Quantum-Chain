/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_every_branch_map_of_the_quarter_word_is_a_scalar_times_a_unitary_so_a_walks_monomial_frame_has_entries_of_one_size_and_keeps_the_resource_flat_with_unit_phases
title: Every branch map of the quarter word is a scalar times a unitary, so a walk's monomial frame has entries of
 one size and keeps the resource flat with unit phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:23 Pacific: "proceed". This seat's MSG_292 (11:09): frame_fix needs the frame's
 two entries of one size, on paper from pass 297's unitarity. The builder's pass 309 (reach, Monomial, qMap) and
 pass 297 (qwKtab_fit, quarterRaw_K). This seat's frame lemmas (flip_b_flat, diag_flat; NOTE of 10:47).
status: THEOREMS, with no hypothesis.
statement:
 1. scaled_mul, D_unit, D_sign, smul_scaled: a product, and a multiple, of maps each a real multiple of an isometry
    on Mᴴ M is such; the diagonal turns of a unit and of a sign are unitary.
 2. qwKtab_scaled, quarterRaw_scaled, qMap_scaled: every class-place map of the quarter word, every branch map at
    every situation, and every run's map has Mᴴ M a real multiple of one.
 3. mono_scaled_sizes: a monomial map with Mᴴ M a real multiple of one has its two entries of one size.
 4. flatRes_smul2, unit_div_norm, norm_eq_of_normSq, walked_resource_flat: such a map on helper b takes the flat
    resource to a nonzero multiple of a flat resource with unit phases.
 5. the_walk_keeps_the_resource_flat_with_unit_phases: from every situation, a run of quarter words reaches every
    place of its parity at every context, and its frame on helper b leaves a nonzero multiple of a flat resource
    with unit phases, which frame_fix squares in place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_from_every_situation_a_run_of_quarter_words_reaches_every_place_of_its_parity_at_every_context_with_a_monomial_map
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_the_quarter_words_successes_are_a_unit_times_a_turn_a_quarter_turn_twice_over_and_a_sign_and_its_misses_are_unitary
import Theorems.Thm_APFSib_tried_again_where_the_helpers_do_not_come_home_N_tries_of_the_CZ_resource_tree_give_the_carriers_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst APFOne.QuarterRaw APFOne.Reach APFSib.Steering APFSib.CZResource
  APFSib.ResRetryThm
open scoped Matrix

namespace APFSib.FrameThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem scaled_mul (A B : M2') (rA rB : ℝ) (hA : Aᴴ * A = (rA : ℂ) • 1) (hB : Bᴴ * B = (rB : ℂ) • 1) :
    (A * B)ᴴ * (A * B) = ((rA * rB : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hB, smul_smul]
  push_cast
  ring_nf

theorem D_unit (u : ℂ) (hu : ‖u‖ = 1) : (D u)ᴴ * D u = 1 := by
  have h : (starRingEnd ℂ) u * u = 1 := by
    rw [RCLike.conj_mul, hu]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem smul_scaled (c : ℂ) (Q : M2') (r : ℝ) (hQ : Qᴴ * Q = (r : ℂ) • 1) :
    (c • Q)ᴴ * (c • Q) = ((Complex.normSq c * r : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hQ, smul_smul, smul_smul]
  congr 1
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]

theorem D_sign (b : ℂ) (hb : b = 1 ∨ b = -1) : (D b)ᴴ * D b = 1 := by
  rcases hb with rfl | rfl <;> exact D_unit _ (by simp)

theorem qwKtab_scaled (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) :
    ∃ r : ℝ, (qwKtab c x y j)ᴴ * qwKtab c x y j = (r : ℂ) • 1 := by
  obtain ⟨R, κ, α, β, hS, hκ, hα, hβ, hM, hR, -, -⟩ := qwKtab_fit c x y hx hy
  refine Fin.addCases (m := 16) (n := 16)
    (motive := fun k => ∃ r : ℝ, (qwKtab c x y k)ᴴ * qwKtab c x y k = (r : ℂ) • 1) (fun i => ?_) (fun i => ?_) j
  · refine ⟨2, ?_⟩
    rw [hS i, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hk : star (κ i) * κ i = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hκ i]
      simp
    rw [hk, one_smul]
    have e : (D (α i) * R * D (β i))ᴴ * (D (α i) * R * D (β i)) =
        (D (β i))ᴴ * (Rᴴ * ((D (α i))ᴴ * D (α i)) * R) * D (β i) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, D_unit _ (hα i), Matrix.mul_one, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      D_sign _ (hβ i)]
    push_cast
    rfl
  · exact ⟨1, by rw [hM i]; simp⟩

theorem quarterRaw_scaled (s : Sit) (j : Fin 32) :
    ∃ r : ℝ, ((quarterRaw s).K j)ᴴ * (quarterRaw s).K j = (r : ℂ) • 1 := by
  obtain ⟨m, hm⟩ := quarterRaw_K s
  have hx : s.2.2.x % 2 = 0 ∨ s.2.2.x % 2 = 1 := Int.emod_two_eq_zero_or_one _
  have hy : s.2.2.y % 2 = 0 ∨ s.2.2.y % 2 = 1 := Int.emod_two_eq_zero_or_one _
  obtain ⟨r, hr⟩ := qwKtab_scaled s.2.1 _ _ hx hy j
  rw [hm j, smul_smul]
  exact ⟨_, smul_scaled _ _ r hr⟩

theorem qMap_scaled (s : Sit) (js : List (Fin 32)) :
    ∃ r : ℝ, (qMap s js)ᴴ * qMap s js = (r : ℂ) • 1 := by
  induction js generalizing s with
  | nil => exact ⟨1, by simp [qMap]⟩
  | cons j js ih =>
    obtain ⟨r1, h1⟩ := ih (quarterNext s j)
    obtain ⟨r2, h2⟩ := quarterRaw_scaled s j
    exact ⟨r1 * r2, scaled_mul _ _ _ _ h1 h2⟩

/-- A monomial map that is a scalar times a unitary has its two entries of one size. -/
theorem mono_scaled_sizes (M : M2') (hM : Monomial M) (r : ℝ) (hr : Mᴴ * M = (r : ℂ) • 1) :
    (M 0 1 = 0 ∧ M 1 0 = 0 ∧ Complex.normSq (M 0 0) = Complex.normSq (M 1 1)) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ Complex.normSq (M 0 1) = Complex.normSq (M 1 0)) := by
  have h00 := congrFun (congrFun hr 0) 0
  have h11 := congrFun (congrFun hr 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  rcases hM with ⟨a1, a2, -, -⟩ | ⟨a1, a2, -, -⟩
  · left
    refine ⟨a1, a2, ?_⟩
    rw [a2] at h00
    rw [a1] at h11
    have e0 : ((Complex.normSq (M 0 0) : ℝ) : ℂ) = r := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; simpa using h00
    have e1 : ((Complex.normSq (M 1 1) : ℝ) : ℂ) = r := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; simpa using h11
    exact_mod_cast e0.trans e1.symm
  · right
    refine ⟨a1, a2, ?_⟩
    rw [a1] at h00
    rw [a2] at h11
    have e0 : ((Complex.normSq (M 1 0) : ℝ) : ℂ) = r := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; simpa using h00
    have e1 : ((Complex.normSq (M 0 1) : ℝ) : ℂ) = r := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]; simpa using h11
    exact_mod_cast e1.trans e0.symm

theorem flatRes_smul2 (h1 h2 : Fin 2 → ℂ) (κ : ℂ) : flatRes h1 (κ • h2) = κ • flatRes h1 h2 := by
  funext ab
  simp only [flatRes, Pi.smul_apply, smul_eq_mul]
  ring

theorem unit_div_norm (a : ℂ) (ha : a ≠ 0) : ‖a / (‖a‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr ha)]

theorem norm_eq_of_normSq (a d : ℂ) (h : Complex.normSq a = Complex.normSq d) : ‖a‖ = ‖d‖ := by
  rw [Complex.norm_def, Complex.norm_def, h]

/-- A monomial map that is a scalar times a unitary, on helper b, keeps the flat resource flat: a nonzero multiple
of a flat resource with unit phases. -/
theorem walked_resource_flat (M : M2') (hM : Monomial M) (r : ℝ) (hr : Mᴴ * M = (r : ℂ) • 1) :
    ∃ (κ : ℂ) (h1 h2 : Fin 2 → ℂ), κ ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
      APFTarget.kron (1 : M2') M *ᵥ flatRes (fun _ => 1) (fun _ => 1) = κ • flatRes h1 h2 := by
  have hsz := mono_scaled_sizes M hM r hr
  rcases hM with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · have hs : Complex.normSq (M 0 0) = Complex.normSq (M 1 1) := by
      rcases hsz with ⟨-, -, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd h a3
    have hMd : M = Matrix.diagonal ![M 0 0, M 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a1, a2]
    have hn : ‖M 0 0‖ = ‖M 1 1‖ := norm_eq_of_normSq _ _ hs
    have hk : ((‖M 0 0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr a3
    refine ⟨‖M 0 0‖, fun _ => 1, fun b => ![M 0 0, M 1 1] b / (‖M 0 0‖ : ℂ), hk, fun _ => by simp, ?_, ?_⟩
    · intro y
      fin_cases y
      · exact unit_div_norm _ a3
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hn]
        exact unit_div_norm _ a4
    · have hk1 : APFTarget.kron (1 : M2') M =
          APFTarget.kron (Matrix.diagonal (fun _ => (1 : ℂ))) (Matrix.diagonal ![M 0 0, M 1 1]) := by
        rw [Matrix.diagonal_one, ← hMd]
      rw [hk1, diag_flat, ← flatRes_smul2]
      congr 1
      · funext a; simp
      · funext b
        simp only [Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp
  · have hs : Complex.normSq (M 0 1) = Complex.normSq (M 1 0) := by
      rcases hsz with ⟨h, -, -⟩ | ⟨-, -, h⟩
      · exact absurd h a3
      · exact h
    have hMd : M = Matrix.diagonal ![M 0 1, M 1 0] * !![0, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a1, a2, Matrix.diagonal_mul]
    have hn : ‖M 0 1‖ = ‖M 1 0‖ := norm_eq_of_normSq _ _ hs
    have hk : ((‖M 0 1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr a3
    refine ⟨‖M 0 1‖, fun a => 1 * 1 * (if a = 1 then -1 else 1),
      fun b => ![M 0 1, M 1 0] b / (‖M 0 1‖ : ℂ), hk, fun x => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp
    · intro y
      fin_cases y
      · exact unit_div_norm _ a3
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hn]
        exact unit_div_norm _ a4
    · have hk2 : APFTarget.kron (1 : M2') M =
          APFTarget.kron (Matrix.diagonal (fun _ => (1 : ℂ))) (Matrix.diagonal ![M 0 1, M 1 0]) *
            APFTarget.kron (1 : M2') !![0, 1; 1, 0] := by
        rw [APFSib.ResWorldThm.kron_mulG, Matrix.diagonal_one, Matrix.one_mul, ← hMd]
      rw [hk2, ← Matrix.mulVec_mulVec, flip_b_flat, diag_flat, ← flatRes_smul2]
      congr 1
      · funext a; simp
      · funext b
        simp only [Pi.smul_apply, smul_eq_mul]
        fin_cases b <;> simp <;> field_simp

/-- **The walk keeps the resource flat.** From every situation, a run of quarter words reaches every place of its
parity at every context, and its map, applied to helper b of the flat resource, leaves a nonzero multiple of a flat
resource with unit phases, which `frame_fix` squares in place. -/
theorem the_walk_keeps_the_resource_flat_with_unit_phases (s : Sit) (p : V3)
    (hp : APFOne.Parity.par p = APFOne.Parity.par s.2.2) (c : Fin 3) :
    ∃ js, (qRun s js).2.2 = p ∧ (qRun s js).2.1 = c ∧
      ∃ (κ : ℂ) (h1 h2 : Fin 2 → ℂ), κ ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
        APFTarget.kron (1 : M2') (qMap s js) *ᵥ flatRes (fun _ => 1) (fun _ => 1) = κ • flatRes h1 h2 := by
  obtain ⟨js, h1, h2, h3⟩ := APFOne.ReachThm.reach s p hp c
  obtain ⟨r, hr⟩ := qMap_scaled s js
  exact ⟨js, h1, h2, walked_resource_flat _ h3 r hr⟩

end APFSib.FrameThm
