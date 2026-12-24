/-
name: APFSib_A_finite_family_of_steps_with_their_ways_back_that_makes_a_context_one_piece_makes_its_way_round_a_quarter_turn_and_has_every_complex_matrix_among_its_weighted_sums
title: A finite family of steps with their ways back that makes a context one piece makes its way round a quarter turn and has every complex matrix among its weighted sums
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 back_too, one_piece_makes_a_way_round_a_quarter_turn, what_every_step_leaves, taken_through_every_step, one_piece_is_enough.
note: That such a family is there to be taken is a premise. Call 8 and record 193 stay in the count, and no saving is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyOfStepsThatLeavesAContextOnePiece

set_option autoImplicit false

namespace APFSib.EnoughHolds

open Matrix

variable {ι S : Type*} [Group ι] [Fintype S] [DecidableEq S]

variable (φ : ι →* Matrix S S ℝ) (ho : ∀ g, φ g⁻¹ = (φ g)ᵀ)

include ho in
theorem back_too (X : Matrix S S ℝ) (h : ∀ g, φ g * X = X * φ g) (g : ι) : φ g * Xᵀ = Xᵀ * φ g := by
  have h1 := congrArg transpose (h g⁻¹)
  rw [transpose_mul, transpose_mul, ho, transpose_transpose] at h1
  exact h1.symm

/-- **6. One piece makes a way round a quarter turn.** Take any table that turns to its opposite when read in the other order, is not
nothing, and is left as it was by every step. Done twice it is less than nothing: a number below nought, everywhere the same. No
knock is supposed. -/
theorem one_piece_makes_a_way_round_a_quarter_turn (h1 : OnePieceFor φ) (J : Matrix S S ℝ) (hJ : Jᵀ = -J) (h0 : J ≠ 0)
    (hc : ∀ g, φ g * J = J * φ g) : ∃ c : ℝ, 0 < c ∧ J * J = -c • 1 := by
  obtain ⟨d, hd⟩ := h1 (J * J) (by rw [transpose_mul, hJ, neg_mul_neg]) fun g => by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have entry : ∀ p, d = -∑ q, J p q * J p q := fun p => by
    have h2 := congrFun (congrFun hd p) p
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    rw [← h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 := congrFun (congrFun hJ p) q
    rw [transpose_apply, Matrix.neg_apply] at h3
    rw [h3]; ring
  obtain ⟨p, q, hpq⟩ : ∃ p q, J p q ≠ 0 := by
    by_contra h2; push Not at h2; exact h0 (by ext p q; exact h2 p q)
  refine ⟨-d, ?_, by rw [neg_neg]; exact hd⟩
  rw [entry p, neg_neg]
  exact lt_of_lt_of_le (mul_self_pos.2 hpq) (Finset.single_le_sum (f := fun q => J p q * J p q) (fun r _ => mul_self_nonneg _) (Finset.mem_univ q))

variable (K : Matrix S S ℝ) (hK : ∃ k, φ k = K) (hKt : Kᵀ = -K) (hKK : K * K = -1) (hc : ∀ g, φ g * K = K * φ g)

include ho hK hKt hKK hc in
/-- What every step leaves as it was is a number and a multiple of the knock. -/
theorem what_every_step_leaves (h1 : OnePieceFor φ) (X : Matrix S S ℝ) (h : ∀ g, φ g * X = X * φ g) :
    ∃ a b : ℝ, X = a • 1 + b • K := by
  have ht := back_too φ ho X h
  obtain ⟨k, rfl⟩ := hK
  obtain ⟨a, ha⟩ := h1 (X + Xᵀ) (by rw [transpose_add, transpose_transpose, add_comm]) fun g => by
    rw [Matrix.mul_add, Matrix.add_mul, h, ht]
  obtain ⟨b, hb⟩ := h1 (φ k * (X - Xᵀ)) (by
      rw [transpose_mul, transpose_sub, transpose_transpose, hKt, Matrix.mul_neg, Matrix.sub_mul, ← h, ← ht, Matrix.mul_sub, neg_sub]) fun g => by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, h, ht]
  have h2 : X - Xᵀ = -b • φ k := by
    have h3 := congrArg (fun M => φ k * M) hb
    simp only [← Matrix.mul_assoc, hKK, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h3
    rw [neg_smul, ← h3, neg_neg]
  refine ⟨a / 2, -b / 2, ?_⟩
  have h4 : (2 : ℝ) • X = a • 1 + -b • φ k := by rw [← ha, ← h2]; module
  calc X = (1 / 2 : ℝ) • ((2 : ℝ) • X) := by module
    _ = _ := by rw [h4]; module

include ho in
theorem step_and_back (g : ι) : (φ g)ᵀ * φ g = 1 := by rw [← ho, ← map_mul, inv_mul_cancel, map_one]

variable [Fintype ι]

include ho hK hKt hKK hc in
/-- A table taken through every step and added up. -/
theorem taken_through_every_step (h1 : OnePieceFor φ) (E : Matrix S S ℝ) :
    (Fintype.card S : ℝ) • ∑ g, φ g * E * (φ g)ᵀ = (Fintype.card ι : ℝ) • (trace E • (1 : Matrix S S ℝ) + trace (Kᵀ * E) • K) := by
  obtain ⟨a, b, hab⟩ := what_every_step_leaves φ ho K hK hKt hKK hc h1 (∑ g, φ g * E * (φ g)ᵀ) fun h => by
    rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft h) fun g => φ g * E * (φ g)ᵀ * φ h]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, map_mul, transpose_mul]
    rw [Matrix.mul_assoc (φ h * φ g * E), Matrix.mul_assoc (φ g)ᵀ, step_and_back φ ho, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have trK : trace K = 0 := by have := congrArg trace hKt; rw [trace_transpose, trace_neg] at this; linarith
  have t1 : (Fintype.card ι : ℝ) * trace E = a * Fintype.card S := by
    have h2 := congrArg trace hab
    rw [trace_sum, trace_add, trace_smul, trace_smul, trK, trace_one, smul_zero, add_zero, smul_eq_mul] at h2
    rw [← h2, Finset.sum_congr rfl fun g _ => show trace (φ g * E * (φ g)ᵀ) = trace E by
      rw [trace_mul_comm, ← Matrix.mul_assoc, step_and_back φ ho, Matrix.one_mul]]
    simp
  have t2 : (Fintype.card ι : ℝ) * trace (Kᵀ * E) = b * Fintype.card S := by
    have h2 := congrArg (fun M => trace (Kᵀ * M)) hab
    simp only [Finset.mul_sum, trace_sum, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Matrix.mul_one] at h2
    have h3 : trace (Kᵀ * K) = Fintype.card S := by rw [hKt, Matrix.neg_mul, hKK, neg_neg, trace_one]
    rw [h3, trace_transpose, trK, smul_zero, zero_add, smul_eq_mul] at h2
    rw [← h2, Finset.sum_congr rfl fun g _ => show trace (Kᵀ * (φ g * E * (φ g)ᵀ)) = trace (Kᵀ * E) by
      have h4 : (φ g)ᵀ * Kᵀ = Kᵀ * (φ g)ᵀ := by rw [← transpose_mul, ← transpose_mul, hc]
      rw [trace_mul_comm, Matrix.mul_assoc, h4, Matrix.mul_assoc, ← Matrix.mul_assoc E, trace_mul_comm, Matrix.mul_assoc, step_and_back φ ho,
        Matrix.mul_one, trace_mul_comm]]
    simp
  rw [hab, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, t1, t2, mul_comm a, mul_comm b]

include ho hK hKt hKK hc in
/-- **7. Enough holds.** If a finite family of steps, with their ways back and the common knock among them, is one piece, then every table
that goes with the knock is a weighted sum of them. On `n` rings those tables are the complex matrices. The weight of each step is how
much it has alike with the table. -/
theorem one_piece_is_enough (h1 : OnePieceFor φ) (Z : Matrix S S ℝ) (hZ : Z * K = K * Z) :
    (Fintype.card S : ℝ) • ∑ g, trace ((φ g)ᵀ * Z) • φ g = (2 * Fintype.card ι : ℝ) • Z := by
  have hKZ : K * Z * Kᵀ = Z := by rw [hKt, Matrix.mul_neg, ← hZ, Matrix.mul_assoc, hKK, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  ext r s
  have e1 : ∀ q p, (Fintype.card S : ℝ) * ∑ g, φ g r s * φ g p q =
      Fintype.card ι * ((if s = q then 1 else 0) * (if r = p then 1 else 0) + K s q * K r p) := fun q p => by
    have h2 := congrFun (congrFun (taken_through_every_step φ ho K hK hKt hKK hc h1 (Matrix.single s q 1)) r) p
    rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply] at h2
    have h3 : trace (Matrix.single s q (1 : ℝ)) = if s = q then 1 else 0 := by
      by_cases h : s = q
      · subst h; simp
      · rw [if_neg h, Matrix.trace_single_eq_of_ne _ _ _ h]
    have h4 : trace (Kᵀ * Matrix.single s q (1 : ℝ)) = K s q := by
      rw [Matrix.trace_mul_single]; simp
    rw [h3, h4] at h2
    simp only [smul_eq_mul] at h2
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]
  have e2 : ((Fintype.card S : ℝ) • ∑ g, trace ((φ g)ᵀ * Z) • φ g) r s = ∑ p, ∑ q, Z p q * ((Fintype.card S : ℝ) * ∑ g, φ g r s * φ g p q) := by
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  have e3 : ∑ p, ∑ q, Z p q * (K s q * K r p) = Z r s := by
    conv_rhs => rw [← hKZ]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e2, Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [e1 q p]]
  have e4 : ∀ p q, Z p q * (Fintype.card ι * ((if s = q then 1 else 0) * (if r = p then 1 else 0) + K s q * K r p)) =
      Fintype.card ι * (if s = q then (if r = p then Z p q else 0) else 0) + Fintype.card ι * (Z p q * (K s q * K r p)) := fun p q => by
    split_ifs <;> ring
  simp only [e4, Finset.sum_add_distrib, ← Finset.mul_sum, e3]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul]
  ring

end APFSib.EnoughHolds
