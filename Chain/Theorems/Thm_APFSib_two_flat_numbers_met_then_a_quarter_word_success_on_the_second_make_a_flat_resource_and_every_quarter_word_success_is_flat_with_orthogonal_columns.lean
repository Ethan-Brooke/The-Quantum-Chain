/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_two_flat_numbers_met_then_a_quarter_word_success_on_the_second_make_a_flat_resource_and_every_quarter_word_success_is_flat_with_orthogonal_columns
title: Two flat numbers met, then a quarter-word success on the second, make a flat resource; and every quarter-word
 success is flat with orthogonal columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 14:49 Pacific: "ok proceed". This seat's NOTE of 14:42 (prep's plan, item 2: the making
 of the flat resource where the helpers meet). The builder's qwKtab_fit (pass 297: each success at the class places a
 unit times a turn, a map R with RᴴR twice the identity and top entries of size one, and a sign) and quarterRaw_K
 (each branch at every situation one over the root of 48 times a power of i times the class table); this seat's
 flatRes (row 184).
status: THEOREMS, from the files named.
statement:
 1. flatRes_of: a vector on the helpers' corners whose four entries have one size, not nought, with the product
    across its diagonal minus the product across the other, is a multiple, not nought, of a flat resource with unit
    phases.
 2. flat_orth_cross: a 2×2 map whose entries have one size, not nought, with orthogonal columns has opposite products
    across its two diagonals.
 3. meet_flat: two numbers, each with entries of one size and not nought, read by a meeting on its record (whether
    their sides agree), then the second taken by a map flat with orthogonal columns, hold a multiple, not nought, of
    a flat resource with unit phases.
 4. making_on_corners: the same from two corners each taken by a flat map, as after an x-reading (which leaves a
    corner, pass 314) and a quarter-word success on each.
 5. DRD_apply, DRD_entry, R_entries, quarter_success_flat: at every situation, each of the quarter word's sixteen
    successes has entries of one size, not nought, and orthogonal columns.
note: Version of 15:56: the name line carries no prefix; nothing else changed. This is the making's algebra along one path: x-readings on both helpers, a quarter-word success on each, their
 meeting, and a quarter-word success on the second. The tree that holds it, its weights, and the walks home and out
 are not here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_at_every_situation_the_one_worlds_x_reading_sends_a_number_one_step_ahead_or_behind_each_with_weight_one_half_whatever_its_start

set_option autoImplicit false

open Matrix APFSib.CZResource

namespace APFSib.MakeResThm

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-- A vector on the helpers' corners whose four entries have one size, not nought, and whose diagonal product is
minus the other: a multiple of a flat resource with unit phases. -/
theorem flatRes_of (ψ : Fin 2 × Fin 2 → ℂ) (h00 : ψ (0, 0) ≠ 0) (hm : ∀ ab, ‖ψ ab‖ = ‖ψ (0, 0)‖)
    (hr : ψ (0, 0) * ψ (1, 1) = -(ψ (0, 1) * ψ (1, 0))) :
    ∃ (c : ℂ) (h1 h2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧ ψ = c • flatRes h1 h2 := by
  have hn : ‖ψ (0, 0)‖ ≠ 0 := norm_ne_zero_iff.mpr h00
  refine ⟨2 * ψ (0, 0), ![1, ψ (1, 0) / ψ (0, 0)], ![1, ψ (0, 1) / ψ (0, 0)], by simpa using h00, ?_, ?_, ?_⟩
  · intro x; fin_cases x
    · simp
    · simp [hm (1, 0), hn]
  · intro y; fin_cases y
    · simp
    · simp [hm (0, 1), hn]
  · funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [flatRes] <;> field_simp
    linear_combination hr

/-- A 2×2 map whose entries have one size, not nought, with orthogonal columns: the products across its diagonals
are opposite. -/
theorem flat_orth_cross (F : M2) (hm : ∀ i j, ‖F i j‖ = ‖F 0 0‖) (h0 : F 0 0 ≠ 0)
    (ho : star (F 0 0) * F 0 1 + star (F 1 0) * F 1 1 = 0) : F 0 0 * F 1 1 = -(F 1 0 * F 0 1) := by
  have e1 : F 0 0 * star (F 0 0) = ((‖F 0 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : F 1 0 * star (F 1 0) = ((‖F 0 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm 1 0]
  have hn : ((‖F 0 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : ‖F 0 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    exact_mod_cast pow_ne_zero 2 this
  have key : ((‖F 0 0‖ ^ 2 : ℝ) : ℂ) * (F 0 0 * F 1 1 + F 1 0 * F 0 1) = 0 := by
    have := congrArg (fun z => F 0 0 * F 1 0 * z) ho
    simp only [mul_zero] at this
    linear_combination this - (F 1 0 * F 0 1) * e1 - (F 0 0 * F 1 1) * e2
  have := (mul_eq_zero.mp key).resolve_left hn
  linear_combination this

/-- **Two flat numbers met, then a flat map on the second, make a flat resource.** Two numbers each with entries of
one size, not nought, read by a meeting on its record r (whether their sides agree), then the second taken by a map
whose entries have one size, not nought, with orthogonal columns: the result is a multiple, not nought, of a flat
resource with unit phases. -/
theorem meet_flat (ua ub : Fin 2 → ℂ) (hua : ‖ua 1‖ = ‖ua 0‖) (hub : ‖ub 1‖ = ‖ub 0‖) (ha : ua 0 ≠ 0)
    (hb : ub 0 ≠ 0) (F : M2) (hm : ∀ i j, ‖F i j‖ = ‖F 0 0‖) (h0 : F 0 0 ≠ 0)
    (ho : star (F 0 0) * F 0 1 + star (F 1 0) * F 1 1 = 0) (r : Bool) :
    ∃ (c : ℂ) (h1 h2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
      (fun ab : Fin 2 × Fin 2 => ∑ y' : Fin 2, F ab.2 y' * ((if decide (ab.1 = y') = r then 1 else 0) *
        (ua ab.1 * ub y'))) = c • flatRes h1 h2 := by
  have hx := flat_orth_cross F hm h0 ho
  have ha1 : ua 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hua; exact ha (norm_eq_zero.mp hua.symm)
  have hb1 : ub 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hub; exact hb (norm_eq_zero.mp hub.symm)
  have hF : ∀ i j, F i j ≠ 0 := fun i j h => by
    have := hm i j; rw [h, norm_zero] at this; exact h0 (norm_eq_zero.mp this.symm)
  cases r
  · refine flatRes_of _ ?_ ?_ ?_
    · simp [Fin.sum_univ_two]; exact ⟨hF 0 1, ha, hb1⟩
    · rintro ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, hm _ _, hua, hub]
    · simp [Fin.sum_univ_two]; linear_combination (ua 0 * ub 1 * ua 1 * ub 0) * hx
  · refine flatRes_of _ ?_ ?_ ?_
    · simp; exact ⟨h0, ha, hb⟩
    · rintro ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [hm _ _, hua, hub]
    · simp; linear_combination (ua 0 * ub 0 * ua 1 * ub 1) * hx

/-- **The making on two corners.** Two numbers at corners ea and eb, each taken by a flat map with orthogonal columns
(a quarter-word success), met on record r, then the second taken by another such map: the two numbers hold a
multiple, not nought, of a flat resource with unit phases. -/
theorem making_on_corners (Fa Fb Gb : M2) (ea eb : Fin 2)
    (hFa : ∀ i j, ‖Fa i j‖ = ‖Fa 0 0‖) (hFa0 : Fa 0 0 ≠ 0)
    (hFb : ∀ i j, ‖Fb i j‖ = ‖Fb 0 0‖) (hFb0 : Fb 0 0 ≠ 0)
    (hG : ∀ i j, ‖Gb i j‖ = ‖Gb 0 0‖) (hG0 : Gb 0 0 ≠ 0)
    (hGo : star (Gb 0 0) * Gb 0 1 + star (Gb 1 0) * Gb 1 1 = 0) (r : Bool) :
    ∃ (c : ℂ) (h1 h2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
      (fun ab : Fin 2 × Fin 2 => ∑ y' : Fin 2, Gb ab.2 y' * ((if decide (ab.1 = y') = r then 1 else 0) *
        (Fa ab.1 ea * Fb y' eb))) = c • flatRes h1 h2 := by
  have nz : ∀ (F : M2), (∀ i j, ‖F i j‖ = ‖F 0 0‖) → F 0 0 ≠ 0 → ∀ i j, F i j ≠ 0 := fun F hm h0 i j h => by
    have := hm i j; rw [h, norm_zero] at this; exact h0 (norm_eq_zero.mp this.symm)
  exact meet_flat (fun x => Fa x ea) (fun y => Fb y eb) ((hFa 1 ea).trans (hFa 0 ea).symm)
    ((hFb 1 eb).trans (hFb 0 eb).symm) (nz Fa hFa hFa0 0 ea) (nz Fb hFb hFb0 0 eb) Gb hG hG0 hGo r

section Quarter

open APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- The entries of a turn, a map and a turn taken together. -/
theorem DRD_apply (α β : ℂ) (R : M2) (a b : Fin 2) :
    (D α * R * D β) a b = (if a = 0 then 1 else α) * R a b * (if b = 0 then 1 else β) := by
  fin_cases a <;> fin_cases b <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Each entry of a turn, a map whose entries have size one, and a sign, taken together, has size one. -/
theorem DRD_entry (α β : ℂ) (hα : ‖α‖ = 1) (hβ : β = 1 ∨ β = -1) (R : M2) (hR : ∀ a b, ‖R a b‖ = 1) (a b : Fin 2) :
    ‖(D α * R * D β) a b‖ = 1 := by
  have hb : ‖β‖ = 1 := by rcases hβ with rfl | rfl <;> simp
  fin_cases a <;> fin_cases b <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hα, hb, hR]

/-- Where Rᴴ R is twice the identity and its top row's entries have size one, all its entries do. -/
theorem R_entries (R : M2) (hR : Rᴴ * R = (2 : ℂ) • 1) (h00 : Complex.normSq (R 0 0) = 1)
    (h01 : Complex.normSq (R 0 1) = 1) (a b : Fin 2) : ‖R a b‖ = 1 := by
  have d0 := congrFun (congrFun hR 0) 0
  have d1 := congrFun (congrFun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at d0 d1
  have n0 : Complex.normSq (R 1 0) = 1 := by
    have := congrArg Complex.re d0
    simp only [Complex.add_re, Complex.star_def, Complex.re_ofNat] at this
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at this
    simp only [Complex.ofReal_re] at this
    linarith
  have n1 : Complex.normSq (R 1 1) = 1 := by
    have := congrArg Complex.re d1
    simp only [Complex.add_re, Complex.star_def, Complex.re_ofNat] at this
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at this
    simp only [Complex.ofReal_re] at this
    linarith
  have key : Complex.normSq (R a b) = 1 := by
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact n0
    · exact n1
  rw [← Real.sqrt_one, ← key, Complex.norm_def]

/-- **Every success of the quarter word, at every situation, is flat with orthogonal columns.** Its entries have one
size, not nought, and its two columns are orthogonal. -/
theorem quarter_success_flat (s : Sit) (i : Fin 16) :
    (∀ a b, ‖(quarterRaw s).K (Fin.castAdd 16 i) a b‖ = ‖(quarterRaw s).K (Fin.castAdd 16 i) 0 0‖) ∧
    (quarterRaw s).K (Fin.castAdd 16 i) 0 0 ≠ 0 ∧
    star ((quarterRaw s).K (Fin.castAdd 16 i) 0 0) * (quarterRaw s).K (Fin.castAdd 16 i) 0 1 +
      star ((quarterRaw s).K (Fin.castAdd 16 i) 1 0) * (quarterRaw s).K (Fin.castAdd 16 i) 1 1 = 0 := by
  obtain ⟨m, hm⟩ := quarterRaw_K s
  obtain ⟨R, κ, α, β, hT, hκ, hα, hβ, -, hR, hR0, hR1⟩ := qwKtab_fit s.2.1 (s.2.2.x % 2) (s.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  have hRe := R_entries R hR hR0 hR1
  set c : ℂ := scale 48 * (Complex.I ^ m (Fin.castAdd 16 i) * κ i) with hc
  have hK : (quarterRaw s).K (Fin.castAdd 16 i) = c • (D (α i) * R * D (β i)) := by
    rw [hm, hT, smul_smul, smul_smul, hc, mul_assoc]
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (APFOne.QuarterRaw.scale_ne_zero 48 (by norm_num)) (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_)
    intro h; have := hκ i; rw [h, map_zero] at this; exact zero_ne_one this
  have he := DRD_entry (α i) (β i) (hα i) (hβ i) R hRe
  rw [hK]
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, he]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc0 ?_
    intro h; have := he 0 0; rw [h, norm_zero] at this; exact zero_ne_one this
  · have hα' : star (α i) * α i = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hα i]; simp
    have e := congrFun (congrFun hR 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero] at e
    simp only [Matrix.smul_apply, smul_eq_mul, DRD_apply]
    simp only [Fin.isValue, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, one_mul, mul_one, star_mul']
    linear_combination (star c * c * β i) * e + (star c * c * β i * star (R 1 0) * R 1 1) * hα'
end Quarter

end APFSib.MakeResThm
