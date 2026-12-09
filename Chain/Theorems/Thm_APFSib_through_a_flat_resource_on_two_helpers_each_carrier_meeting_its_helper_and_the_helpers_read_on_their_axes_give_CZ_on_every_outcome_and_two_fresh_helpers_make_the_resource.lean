/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_through_a_flat_resource_on_two_helpers_each_carrier_meeting_its_helper_and_the_helpers_read_on_their_axes_give_CZ_on_every_outcome_and_two_fresh_helpers_make_the_resource
title: Through a flat resource on two helpers, each carrier meeting its helper and the helpers read on their axes give
 CZ on every outcome; and two fresh helpers make the resource
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 09:53 and 09:58 Pacific ("if you think about your problem for a bit it will disolve";
 "yes, proceed"). This seat's MSG_286 (09:59). The Def filed with this file (APFSib.CZResource). The builder's
 `APFOne.Universal.cnot` (row 179).
status: THEOREMS on matrices. Nothing here is of the world but the shapes named.
statement:
 1. read_diag_embed: read through a row on the helpers, after a diagonal, from a resource beside the carriers: a
    diagonal on the carriers, each entry a sum over the helpers' corners.
 2. cz_through_a_flat_resource: for every pair of meeting records, every pair of sides read and every pair of axes,
    readHelpers · meetPairs · resIn (flatRes h1 h2) = ¼ (diag corrC ⊗ diag corrT) · CZ.
 3. corrC_norm, corrT_norm, the_gate_is_a_quarter_of_a_unitary: where each axis and each h is of size one, each
    correction entry is of size one, and each outcome's map M has Mᴴ M = 1/16; so every outcome has weight 1/16
    whatever the carriers' state.
 4. resource_from_two_fresh_helpers: two helpers at both sides, met (record r), and the unscaled H turn on b, leave
    prepRes r, a flat resource with h1 one and h2 of size one.
 5. cz_and_cnot: the unscaled H turns on the second carrier around CZ are twice the builder's CNOT.
note: The carriers here only meet. No turn of the H kind and no move falls on them. Every such turn falls on a fresh
 helper (item 4), before the helper touches a carrier. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ACZResourceOnTwoHelpersEachCarrierMeetingItsHelperTheHelpersReadOnTheirAxesTheCorrectionsAndCZ
import Definitions.Def_APFOne_TwoCarriersTheControlledTurnTheExchangeOnTheSecondControlledByTheFirstTheTwoLevelTurnsAndTheGatesOfLocalTurnsAndTheExchange

set_option autoImplicit false

open Matrix

namespace APFSib.CZResourceThm

open APFSib.CZResource

/-- Read through a row on the helpers, after a diagonal on the four numbers, from a resource beside the carriers: a
diagonal on the carriers, each entry the sum over the helpers' corners. -/
theorem read_diag_embed (ρ R : Fin 2 × Fin 2 → ℂ) (π : W4 → ℂ) :
    (Matrix.of fun (y : Fin 2 × Fin 2) (w : W4) => if w.1 = y then ρ w.2 else 0) * Matrix.diagonal π *
        (Matrix.of fun (w : W4) (y : Fin 2 × Fin 2) => if w.1 = y then R w.2 else 0) =
      Matrix.diagonal fun y => ∑ ab, ρ ab * π (y, ab) * R ab := by
  ext y y'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_diagonal, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single y]
    · simp only [if_true]
    · intro y0 _ hy0
      simp [hy0]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun y0 _ => Finset.sum_eq_zero (fun ab _ => ?_))
    by_cases h0 : y0 = y
    · subst h0
      simp [h]
    · simp [h0]

theorem kron_diag (g1 g2 : Fin 2 → ℂ) :
    APFTarget.kron (Matrix.diagonal g1) (Matrix.diagonal g2) = Matrix.diagonal fun y => g1 y.1 * g2 y.2 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [APFTarget.kron, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

theorem sqrt2_mul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **CZ through a flat resource.** On every pair of meeting records, every pair of sides read and every pair of
axes, the carriers get a quarter of CZ after a diagonal on each carrier. -/
theorem cz_through_a_flat_resource (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (h1 h2 : Fin 2 → ℂ) :
    readHelpers m1 v1 m2 v2 * meetPairs s1 s2 * resIn (flatRes h1 h2) =
      (1 / 4 : ℂ) • (APFTarget.kron (Matrix.diagonal (corrC s1 s2 m1 v1 h1))
        (Matrix.diagonal (corrT s1 s2 m2 v2 h2)) * czM) := by
  refine (read_diag_embed (fun ab => rowAxis m1 v1 ab.1 * rowAxis m2 v2 ab.2) (flatRes h1 h2)
    (fun w => (if decide (w.1.1 = w.2.1) = s1 then (1 : ℂ) else 0) *
      (if decide (w.1.2 = w.2.2) = s2 then (1 : ℂ) else 0))).trans ?_
  rw [kron_diag, czM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext y
  obtain ⟨x, z⟩ := y
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, sq, sqrt2_mul, one_div]
  simp only [rowAxis, flatRes, corrC, corrT, met]
  set W1 : ℂ := if m1 then v1 else -v1 with hW1
  set W2 : ℂ := if m2 then v2 else -v2 with hW2
  fin_cases x <;> fin_cases z <;> cases s1 <;> cases s2 <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp only [hinv] <;> ring

theorem corrC_norm (s1 s2 m1 : Bool) (v1 : ℂ) (h1 : Fin 2 → ℂ) (hv : ‖v1‖ = 1) (hh : ∀ a, ‖h1 a‖ = 1)
    (x : Fin 2) : ‖corrC s1 s2 m1 v1 h1 x‖ = 1 := by
  unfold corrC
  rw [norm_mul, norm_mul, norm_mul, hh]
  have e1 : ‖(if met s1 x = 0 then (1 : ℂ) else if m1 then v1 else -v1)‖ = 1 := by
    split_ifs <;> simp [hv]
  have e2 : ‖(if x = 1 ∧ s2 = false then (-1 : ℂ) else 1)‖ = 1 := by split_ifs <;> simp
  have e3 : ‖(if s1 = false ∧ s2 = false then (-1 : ℂ) else 1)‖ = 1 := by split_ifs <;> simp
  rw [e1, e2, e3]
  norm_num

theorem corrT_norm (s1 s2 m2 : Bool) (v2 : ℂ) (h2 : Fin 2 → ℂ) (hv : ‖v2‖ = 1) (hh : ∀ a, ‖h2 a‖ = 1)
    (y : Fin 2) : ‖corrT s1 s2 m2 v2 h2 y‖ = 1 := by
  unfold corrT
  rw [norm_mul, norm_mul, hh]
  have e1 : ‖(if met s2 y = 0 then (1 : ℂ) else if m2 then v2 else -v2)‖ = 1 := by
    split_ifs <;> simp [hv]
  have e2 : ‖(if y = 1 ∧ s1 = false then (-1 : ℂ) else 1)‖ = 1 := by split_ifs <;> simp
  rw [e1, e2]
  norm_num

/-- Where each axis and each phase of the resource is of size one, each outcome's map is a quarter of a unitary:
every outcome has weight one sixteenth, whatever the carriers' state. -/
theorem the_gate_is_a_quarter_of_a_unitary (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (h1 h2 : Fin 2 → ℂ)
    (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1) (hh1 : ∀ a, ‖h1 a‖ = 1) (hh2 : ∀ b, ‖h2 b‖ = 1) :
    (readHelpers m1 v1 m2 v2 * meetPairs s1 s2 * resIn (flatRes h1 h2))ᴴ *
        (readHelpers m1 v1 m2 v2 * meetPairs s1 s2 * resIn (flatRes h1 h2)) =
      (1 / 16 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [cz_through_a_flat_resource, kron_diag, czM, Matrix.diagonal_mul_diagonal, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hn : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := by
    intro z hz
    rw [RCLike.star_def, RCLike.conj_mul, hz]
    simp
  ext y y'
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hc := hn _ (corrC_norm s1 s2 m1 v1 h1 hv1 hh1 y.1)
    have ht := hn _ (corrT_norm s1 s2 m2 v2 h2 hv2 hh2 y.2)
    have hz : star (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1) * (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1) = 1 := by
      split_ifs <;> simp
    simp only [Pi.star_apply, star_mul', smul_eq_mul]
    calc star (1 / 4 : ℂ) * (1 / 4) *
          (star (corrC s1 s2 m1 v1 h1 y.1) * star (corrT s1 s2 m2 v2 h2 y.2) *
            star (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1) *
            (corrC s1 s2 m1 v1 h1 y.1 * corrT s1 s2 m2 v2 h2 y.2 * (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1)))
        = star (1 / 4 : ℂ) * (1 / 4) * ((star (corrC s1 s2 m1 v1 h1 y.1) * corrC s1 s2 m1 v1 h1 y.1) *
            (star (corrT s1 s2 m2 v2 h2 y.2) * corrT s1 s2 m2 v2 h2 y.2) *
            (star (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1) * (if y.1 = 1 ∧ y.2 = 1 then (-1 : ℂ) else 1))) := by
          ring
      _ = 1 / 16 * 1 := by
          rw [hc, ht, hz]
          norm_num
  · rw [if_neg h, if_neg h]
    simp

/-- Two fresh helpers at both sides, met with record `r`, and the unscaled H turn on b, leave `prepRes r`. -/
theorem resource_from_two_fresh_helpers (r : Bool) :
    APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) !![1, 1; 1, -1] *ᵥ
        (Matrix.diagonal (fun ab : Fin 2 × Fin 2 => if decide (ab.1 = ab.2) = r then (1 : ℂ) else 0) *ᵥ
          fun _ => (1 / 2 : ℂ)) = prepRes r := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> cases r <;>
    simp [Matrix.mulVec, dotProduct, APFTarget.kron, Matrix.diagonal_apply, prepRes, flatRes,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem prepRes_flat (r : Bool) :
    ∀ b : Fin 2, ‖(if r then (1 : ℂ) else if b = 1 then -1 else 1)‖ = 1 := by
  intro b
  split_ifs <;> simp

/-- The unscaled H turns on the second carrier around CZ are twice CNOT. -/
theorem cz_and_cnot :
    APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) !![1, 1; 1, -1] * czM *
        APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) !![1, 1; 1, -1] = (2 : ℂ) • APFOne.Universal.cnot := by
  ext ⟨c, t⟩ ⟨c', t'⟩
  fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
    simp [APFTarget.kron, czM, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.one_apply, APFOne.Universal.cnot, APFOne.Universal.ctrl, APFOne.Universal.P0, APFOne.Universal.P1,
      APFOne.Universal.Xm] <;> norm_num

end APFSib.CZResourceThm
