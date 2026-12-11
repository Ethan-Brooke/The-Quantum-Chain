/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_given_trees_near_each_gate_and_yes_no_trees_near_every_positive_contraction_on_one_number_every_positive_contraction_on_rank_four_is_near_an_effect_of_the_joint_read_and_held
title: Given trees near each gate, and yes/no trees near every positive contraction on one number, every positive
 contraction on rank four is near an effect of the joint fragment, with meetings read and with meetings held or read:
 the effect clause of the closure reading on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 20:08 Pacific: "Proceed". This seat's plan of 11:09, item 3; the builder's MSG_324 and
 MSG_325 (the named representation and the form hE). The builder's row 193
 (every_unitary_on_rank_four_is_approached, ct_eq); row 185 (carriers_sum_one, onWay4_zero, onWay4_one, kron_mulG);
 this seat's labelled trees (20:40). Mathlib's spectral theorem for hermitian matrices
 (Matrix.IsHermitian.spectral_theorem).
status: PROVED, given the gate trees and the one-number effect trees named in the statement; they are not
 discharged here.
statement: in words.
 1. (sandwich_entry, col_sum_one, sandwich_small) Where maps C sum to one in adjoint-times-map and each X has
    entries of size at most η, the sum of Cᴴ X C has entries of size at most 4 η.
 2. (unit_conj, unit_total, dual_near) If the channel of maps C is entry by entry ε-near Q · Qᴴ on every matrix,
    weighed by the sum of its entries' sizes, then the sum of Cᴴ X C is entry by entry ε-near Qᴴ X Q, weighed by
    the sum of the sizes of X's entries.
 3. (pos_diag, posContraction_diag, diag_split, kron_near) A real diagonal matrix with entries from nought to one
    is a positive contraction; a diagonal matrix on the two carriers' corners is P ⊗ B₀ + (1 − P) ⊗ B₁ with P the
    first corner's projector; and products of near matrices are near.
 4. (herm_diag, eig_form, eig_bounds) A hermitian matrix on the carriers' corners is Qᴴ D Q with Q unitary and D
    real diagonal; and for a positive contraction D's entries lie from nought to one.
 5. (every_positive_contraction_on_rank_four_is_near_the_effect_of_a_labelled_tree) Given trees near each gate
    where Inv holds, and at every situation of one number a yes/no tree whose eff is near any positive contraction
    on rank two: at every s0 with Inv s0, for every positive contraction E on Fin 4 and every ε above nought there
    is a labelled tree with two labels whose full effect at label 1, between the helpers' start and read on the
    corners, is ε-near E.
 6. (the_effect_clause_on_rank_four_with_meetings_read, the_effect_clause_on_rank_four_with_meetings_held_or_read)
    So the joint fragment's effect clause holds on its named representation, in both worlds.
note: The tree is: a tree near Q; then a yes/no tree on the first carrier near the first corner's projector; then
 on the second carrier a yes/no tree near diag(d_a0, d_a1), chosen by the first answer. It needs no product leaves
 and no Inv at the ends. The measurement clause is not claimed here, and is not a port of this (MSG_326, point 3).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Theorems.Thm_APFSib_a_labelled_trees_effect_on_the_joint_is_its_full_effect_between_the_helpers_start_a_graft_sums_the_follow_ons_over_the_first_trees_leaves_and_a_yes_no_tree_runs_on_one_number

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.CZResource APFSib.ResWorld APFSib.ResWorldThm APFSib.JointBridge
  APFSib.JointFrag APFSib.JointFragH APFSib.HoldWorld APFSib.LabelTree APFSib.LabelTreeThm APFSib.TwoPairs
  APFOne.Chain APFOne.ChainThm

namespace APFSib.JointEffThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Sandwich

theorem sandwich_entry (C X : M4) (i j : Fin 2 × Fin 2) :
    (Cᴴ * X * C) i j = ∑ a, ∑ b, star (C a i) * X a b * C b j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem col_sum_one {ι : Type} [Fintype ι] (C : ι → M4) (hC : ∑ q, (C q)ᴴ * C q = 1) (i : Fin 2 × Fin 2) :
    ∑ q, ∑ a, ‖C q a i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hC i) i
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have e : ∀ q a, star (C q a i) * C q a i = (((‖C q a i‖ ^ 2 : ℝ)) : ℂ) := fun q a => by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  simp only [e] at h
  exact_mod_cast h

/-- Where maps `C` sum to one in adjoint-times-map and each `X` has entries of size at most η, the sum of
Cᴴ X C has entries of size at most 4 η. -/
theorem sandwich_small {ι : Type} [Fintype ι] (C X : ι → M4) (hC : ∑ q, (C q)ᴴ * C q = 1) (η : ℝ) (hη : 0 ≤ η)
    (hX : ∀ q a b, ‖X q a b‖ ≤ η) (i j : Fin 2 × Fin 2) :
    ‖(∑ q, (C q)ᴴ * X q * C q) i j‖ ≤ 4 * η := by
  have key : ∀ q, ‖((C q)ᴴ * X q * C q) i j‖ ≤ 2 * η * (∑ a, ‖C q a i‖ ^ 2 + ∑ b, ‖C q b j‖ ^ 2) := by
    intro q
    rw [sandwich_entry]
    have hterm : ∀ a b, ‖star (C q a i) * X q a b * C q b j‖ ≤ η / 2 * (‖C q a i‖ ^ 2 + ‖C q b j‖ ^ 2) := by
      intro a b
      rw [norm_mul, norm_mul, norm_star]
      have h2 := norm_nonneg (C q a i)
      have h3 := norm_nonneg (C q b j)
      have hxy : ‖C q a i‖ * ‖C q b j‖ ≤ (‖C q a i‖ ^ 2 + ‖C q b j‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖C q a i‖ - ‖C q b j‖)]
      calc ‖C q a i‖ * ‖X q a b‖ * ‖C q b j‖ = ‖X q a b‖ * (‖C q a i‖ * ‖C q b j‖) := by ring
        _ ≤ η * (‖C q a i‖ * ‖C q b j‖) := mul_le_mul_of_nonneg_right (hX q a b) (mul_nonneg h2 h3)
        _ ≤ η * ((‖C q a i‖ ^ 2 + ‖C q b j‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left hxy hη
        _ = η / 2 * (‖C q a i‖ ^ 2 + ‖C q b j‖ ^ 2) := by ring
    calc ‖∑ a, ∑ b, star (C q a i) * X q a b * C q b j‖
        ≤ ∑ a, ∑ b, ‖star (C q a i) * X q a b * C q b j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
      _ ≤ ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, η / 2 * (‖C q a i‖ ^ 2 + ‖C q b j‖ ^ 2) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hterm a b))
      _ = 2 * η * (∑ a, ‖C q a i‖ ^ 2 + ∑ b, ‖C q b j‖ ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
          push_cast
          ring
  rw [Matrix.sum_apply]
  calc ‖∑ q, ((C q)ᴴ * X q * C q) i j‖ ≤ ∑ q, ‖((C q)ᴴ * X q * C q) i j‖ := norm_sum_le _ _
    _ ≤ ∑ q, 2 * η * (∑ a, ‖C q a i‖ ^ 2 + ∑ b, ‖C q b j‖ ^ 2) := Finset.sum_le_sum (fun q _ => key q)
    _ = 4 * η := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, col_sum_one C hC i, col_sum_one C hC j]
        ring

theorem unit_conj (K : M4) (i j a b : Fin 2 × Fin 2) :
    (K * (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) * Kᴴ) b a =
      K b j * star (K a i) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro n _ hn
    have : ∑ m, K b m * (if m = j ∧ n = i then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero (fun m _ => by simp [hn])
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem unit_total (i j : Fin 2 × Fin 2) :
    ∑ a, ∑ b, ‖(Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) a b‖ = 1 := by
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro n _ hn
      simp [hn]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    exact Finset.sum_eq_zero (fun n _ => by simp [hm])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- If the channel of maps `C` is entry by entry ε-near Q · Qᴴ on every matrix, weighed by the sum of the sizes of
its entries, then the sum of Cᴴ X C is entry by entry ε-near Qᴴ X Q, weighed by the sum of the sizes of X's
entries. -/
theorem dual_near {ι : Type} [Fintype ι] (C : ι → M4) (Q X : M4) (ε : ℝ)
    (h : ∀ (ρ : M4) (a b : Fin 2 × Fin 2),
      ‖(∑ q, C q * ρ * (C q)ᴴ - Q * ρ * Qᴴ : M4) a b‖ ≤ ε * ∑ a, ∑ b, ‖ρ a b‖)
    (i j : Fin 2 × Fin 2) :
    ‖(∑ q, (C q)ᴴ * X * C q - Qᴴ * X * Q : M4) i j‖ ≤ ε * ∑ a, ∑ b, ‖X a b‖ := by
  have hε : 0 ≤ ε := by
    have h0 := h (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) i j
    rw [unit_total, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have e1 : (∑ q, (C q)ᴴ * X * C q - Qᴴ * X * Q : M4) i j = ∑ a, ∑ b, X a b *
      (∑ q, C q * (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) * (C q)ᴴ -
        Q * (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) * Qᴴ : M4) b a := by
    simp only [Matrix.sub_apply, Matrix.sum_apply, sandwich_entry, unit_conj, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun q _ => ?_))
      ring
    · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
  rw [e1]
  calc ‖∑ a, ∑ b, X a b * (∑ q, C q * (Matrix.of fun m n : Fin 2 × Fin 2 =>
          if m = j ∧ n = i then (1 : ℂ) else 0) * (C q)ᴴ -
        Q * (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) * Qᴴ : M4) b a‖
      ≤ ∑ a, ∑ b, ‖X a b * (∑ q, C q * (Matrix.of fun m n : Fin 2 × Fin 2 =>
          if m = j ∧ n = i then (1 : ℂ) else 0) * (C q)ᴴ -
        Q * (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) * Qᴴ : M4) b a‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
    _ ≤ ∑ a, ∑ b, ‖X a b‖ * ε := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
        rw [norm_mul]
        have hb := h (Matrix.of fun m n : Fin 2 × Fin 2 => if m = j ∧ n = i then (1 : ℂ) else 0) b a
        rw [unit_total, mul_one] at hb
        exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ε * ∑ a, ∑ b, ‖X a b‖ := by
        simp only [← Finset.sum_mul]
        ring

end Sandwich

section Diagonal

theorem pos_diag {n : ℕ} (d : Fin n → ℝ) (h : ∀ i, 0 ≤ d i) :
    APFTarget.Pos (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij), star_zero]
  · have e : ∀ i, ∑ j, star (v i) * (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)) i j * v j =
        ((d i * Complex.normSq (v i) : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, Complex.star_def]
        have := Complex.normSq_eq_conj_mul_self (z := v i)
        push_cast
        rw [this]
        ring
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), mul_zero, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    simp only [e, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (h i) (Complex.normSq_nonneg _))

/-- A real diagonal matrix with entries from nought to one is a positive contraction. -/
theorem posContraction_diag {n : ℕ} (d : Fin n → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) :
    APFTarget.PosContraction (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)) := by
  refine ⟨pos_diag d h0, ?_⟩
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) =
      Matrix.diagonal fun i => (((1 - d i : ℝ)) : ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext i
    push_cast
    rfl
  rw [e]
  exact pos_diag (fun i => 1 - d i) (fun i => sub_nonneg.mpr (h1 i))

/-- A diagonal matrix on the two carriers' corners is P ⊗ B₀ + (1 − P) ⊗ B₁, with P the first corner's projector
and B₀, B₁ the diagonal blocks. -/
theorem diag_split (d : Fin 2 × Fin 2 → ℂ) :
    (Matrix.diagonal d : M4) =
      APFTarget.kron (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
          (Matrix.diagonal fun b : Fin 2 => d (0, b)) +
        APFTarget.kron ((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
          (Matrix.diagonal fun b : Fin 2 => d (1, b)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.add_apply, APFTarget.kron, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
    Prod.mk.injEq]
  fin_cases a <;> fin_cases a' <;> by_cases hb : b = b' <;> simp [hb]

theorem kron_near (P P' Bm Bm' : M2') (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hP : ∀ a b, ‖P' a b - P a b‖ ≤ η) (hB : ∀ a b, ‖Bm' a b - Bm a b‖ ≤ η)
    (hP1 : ∀ a b, ‖P a b‖ ≤ 1) (hB1 : ∀ a b, ‖Bm a b‖ ≤ 1) (p q : Fin 2 × Fin 2) :
    ‖APFTarget.kron P' Bm' p q - APFTarget.kron P Bm p q‖ ≤ 3 * η := by
  have e : APFTarget.kron P' Bm' p q - APFTarget.kron P Bm p q =
      (P' p.1 q.1 - P p.1 q.1) * Bm' p.2 q.2 + P p.1 q.1 * (Bm' p.2 q.2 - Bm p.2 q.2) := by
    simp only [APFTarget.kron]
    ring
  have hB' : ‖Bm' p.2 q.2‖ ≤ 1 + η := by
    have := norm_add_le (Bm' p.2 q.2 - Bm p.2 q.2) (Bm p.2 q.2)
    rw [sub_add_cancel] at this
    linarith [hB p.2 q.2, hB1 p.2 q.2]
  rw [e]
  calc ‖(P' p.1 q.1 - P p.1 q.1) * Bm' p.2 q.2 + P p.1 q.1 * (Bm' p.2 q.2 - Bm p.2 q.2)‖
      ≤ ‖P' p.1 q.1 - P p.1 q.1‖ * ‖Bm' p.2 q.2‖ + ‖P p.1 q.1‖ * ‖Bm' p.2 q.2 - Bm p.2 q.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ η * (1 + η) + 1 * η :=
        add_le_add (mul_le_mul (hP _ _) hB' (norm_nonneg _) hη)
          (mul_le_mul (hP1 _ _) (hB _ _) (norm_nonneg _) zero_le_one)
    _ ≤ 3 * η := by nlinarith

end Diagonal

section Spectral

/-- A hermitian matrix on the carriers' corners is Qᴴ D Q with Q unitary and D real diagonal. -/
theorem herm_diag (E' : M4) (hE : E'.IsHermitian) :
    ∃ (Q : M4) (lam : Fin 2 × Fin 2 → ℝ), Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      E' = Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q := by
  have h := hE.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hu := hE.eigenvectorUnitary.2
  refine ⟨(hE.eigenvectorUnitary : M4)ᴴ, hE.eigenvalues, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hu
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  · rw [Matrix.conjTranspose_conjTranspose]
    exact h

/-- The form of a matrix on Fin 4 at a row of Q, read through the corners, is the diagonal entry of Q M Qᴴ. -/
theorem eig_form (M : Matrix (Fin 4) (Fin 4) ℂ) (Q : M4) (p : Fin 2 × Fin 2) :
    ∑ k, ∑ l, star (star (Q p (corners.symm k))) * M k l * star (Q p (corners.symm l)) =
      (Q * M.submatrix corners corners * Qᴴ) p p := by
  have hL : ∑ k, ∑ l, star (star (Q p (corners.symm k))) * M k l * star (Q p (corners.symm l)) =
      ∑ a, ∑ b, Q p a * M (corners a) (corners b) * star (Q p b) := by
    rw [← Equiv.sum_comp corners
      (fun k => ∑ l, star (star (Q p (corners.symm k))) * M k l * star (Q p (corners.symm l)))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Equiv.sum_comp corners
      (fun l => star (star (Q p (corners.symm (corners a)))) * M (corners a) l * star (Q p (corners.symm l)))]
    simp only [Equiv.symm_apply_apply, star_star]
  rw [hL]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- For a positive contraction on Fin 4 read on the corners as Qᴴ D Q, with Q unitary and D real diagonal, the
entries of D lie from nought to one. -/
theorem eig_bounds (E : Matrix (Fin 4) (Fin 4) ℂ) (hE : APFTarget.PosContraction E) (Q : M4)
    (lam : Fin 2 × Fin 2 → ℝ) (hQ2 : Q * Qᴴ = 1)
    (hEQ : E.submatrix corners corners = Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q)
    (p : Fin 2 × Fin 2) : 0 ≤ lam p ∧ lam p ≤ 1 := by
  have hD : Q * E.submatrix corners corners * Qᴴ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by
    rw [hEQ]
    calc Q * (Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q) * Qᴴ
        = (Q * Qᴴ) * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * (Q * Qᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
  have h0 := hE.1.2 (fun k => star (Q p (corners.symm k)))
  rw [eig_form, hD, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h0
  have h1 := hE.2.2 (fun k => star (Q p (corners.symm k)))
  have e1 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) - E).submatrix corners corners = 1 - E.submatrix corners corners := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [eig_form, e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ2, hD, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h1
  have h1' : (0 : ℝ) ≤ 1 - lam p := by
    have : ((1 : ℂ) - ((lam p : ℝ) : ℂ)).re = 1 - lam p := by simp
    rw [this] at h1
    exact h1
  exact ⟨h0, by linarith⟩

end Spectral

section TheClause

variable {S : Type} {A : S → Type}

theorem near_norm {a b : Type} (ε : ℝ) (X Y : Matrix a b ℂ) (h : APFTarget.Near ε X Y) (i : a) (j : b) :
    ‖X i j - Y i j‖ ≤ 2 * ε := by
  have h1 := (h i j).1
  have h2 := (h i j).2
  have := Complex.norm_le_abs_re_add_abs_im (X i j - Y i j)
  linarith

theorem onWay4_zero_one (X F : M2') : onWay4 0 X * onWay4 1 F = APFTarget.kron (APFTarget.kron X F) (1 : M4) := by
  rw [onWay4_zero, onWay4_one, kron_mulG, kron_mulG, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]

theorem onWay4_one_zero (X F : M2') : onWay4 1 F * onWay4 0 X = APFTarget.kron (APFTarget.kron X F) (1 : M4) := by
  rw [onWay4_zero, onWay4_one, kron_mulG, kron_mulG, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]

/-- **Every positive contraction on rank four is near the effect of a labelled tree.** Given trees near each gate
where Inv holds, and at every situation of one number a yes/no tree whose eff is near any positive contraction on
rank two: at every s0 with Inv s0, for every positive contraction E on Fin 4 and every ε above nought there is a
labelled tree with two labels whose full effect at label 1, between the helpers' start and read on the corners, is
ε-near E. -/
theorem every_positive_contraction_on_rank_four_is_near_the_effect_of_a_labelled_tree
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (hE2 : ∀ (x : S) (F : M2'), APFTarget.PosContraction F → ∀ ε : ℝ, 0 < ε →
      ∃ t : Tree A sem x, APFTarget.Near ε (eff t) F)
    (s0 : Fin 4 → S) (h0 : Inv s0) (E : Matrix (Fin 4) (Fin 4) ℂ) (hE : APFTarget.PosContraction E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) 2 s0,
      APFTarget.Near ε (Matrix.of fun k l =>
        (helpersInᴴ * fullEff T 1 * helpersIn : M4) (corners.symm k) (corners.symm l)) E := by
  -- the spectral form of E on the corners
  have hHerm : (E.submatrix corners corners).IsHermitian := by
    ext p q
    rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    exact (hE.1.1 (corners q) (corners p)).symm
  obtain ⟨Q, lam, hQ1, hQ2, hEQ⟩ := herm_diag _ hHerm
  have hlam := eig_bounds E hE Q lam hQ2 hEQ
  -- a tree near Q
  obtain ⟨t, -, ht⟩ := every_unitary_on_rank_four_is_approached sem meets Inv hleft hright hcz Q
    (by rw [ct_eq]; exact hQ1) (ε / 64) (by positivity) s0 h0
  -- the one-number trees
  obtain ⟨η, hη0, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 96 :=
    ⟨min (ε / 96) 1, lt_min (by positivity) one_pos, min_le_right _ _, min_le_left _ _⟩
  have hP0 : APFTarget.PosContraction
      (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) :=
    posContraction_diag (fun a : Fin 2 => if a = 0 then 1 else 0)
      (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num)
  have hB : ∀ c : Fin 2, APFTarget.PosContraction (Matrix.diagonal fun b : Fin 2 => ((lam (c, b) : ℝ) : ℂ)) :=
    fun c => posContraction_diag (fun b => lam (c, b)) (fun b => (hlam (c, b)).1) (fun b => (hlam (c, b)).2)
  choose tP hP using fun x : S => hE2 x _ hP0 (η / 2) (by positivity)
  choose tB hBt using fun (c : Fin 2) (x : S) => hE2 x _ (hB c) (η / 2) (by positivity)
  -- on the second carrier, steered on the first answer
  have hin : ∀ (c : Fin 2) (s' : Fin 4 → S), ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) 2 s',
      fullEff T 1 = onWay4 1 (eff (tB c (s' 1))) := by
    intro c s'
    obtain ⟨T, hT⟩ := a_yes_no_tree_on_one_number sem meets 1 (1 : Fin 2) (fun s'' => LTreeM.leaf s'' 1)
      (fun s'' => LTreeM.leaf s'' 0) (fun _ => True) (fun _ _ _ => trivial) 1 0
      (fun _ _ => by show (if (1 : Fin 2) = 1 then (1 : Matrix W4 W4 ℂ) else 0) = 1; rw [if_pos rfl])
      (fun _ _ => by
        show (if (0 : Fin 2) = 1 then (1 : Matrix W4 W4 ℂ) else 0) = 0
        rw [if_neg (by decide)])
      (fun X => by rw [Matrix.one_mul, Matrix.mul_one]) (fun X => by rw [Matrix.zero_mul, Matrix.mul_zero])
      (tB c (s' 1)) s' rfl trivial
    exact ⟨T, by rw [hT, Matrix.mul_one, Matrix.mul_zero, add_zero]⟩
  choose KT hKT using hin
  have hout : ∀ s : Fin 4 → S, ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) 2 s,
      fullEff T 1 = APFTarget.kron (APFTarget.kron (eff (tP (s 0))) (eff (tB 0 (s 1))) +
        APFTarget.kron (1 - eff (tP (s 0))) (eff (tB 1 (s 1)))) (1 : M4) := by
    intro s
    obtain ⟨T, hT⟩ := a_yes_no_tree_on_one_number sem meets 0 (1 : Fin 2) (KT 0) (KT 1) (fun s' => s' 1 = s 1)
      (fun s' x hs' => by
        show Function.update s' 0 x 1 = s 1
        rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
        exact hs')
      (onWay4 1 (eff (tB 0 (s 1)))) (onWay4 1 (eff (tB 1 (s 1))))
      (fun s' hs' => by rw [hKT 0 s', hs']) (fun s' hs' => by rw [hKT 1 s', hs'])
      (fun X => by rw [onWay4_one_zero, onWay4_zero_one]) (fun X => by rw [onWay4_one_zero, onWay4_zero_one])
      (tP (s 0)) s rfl rfl
    refine ⟨T, ?_⟩
    rw [hT, onWay4_zero_one, onWay4_zero_one]
    ext x y
    simp only [Matrix.add_apply, APFTarget.kron, add_mul]
  choose DT hDT using hout
  refine ⟨graftL t DT, ?_⟩
  -- the effect on the carriers
  have hgraft := graft_carriers t DT (1 : Fin 2)
    (fun s => APFTarget.kron (eff (tP (s 0))) (eff (tB 0 (s 1))) +
      APFTarget.kron (1 - eff (tP (s 0))) (eff (tB 1 (s 1)))) hDT
  -- each follow-on is near D
  have hPn : ∀ a b : Fin 2, ‖(Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b‖ ≤ 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Complex.norm_real]
      split_ifs <;> norm_num
    · rw [Matrix.diagonal_apply_ne _ hab, norm_zero]
      exact zero_le_one
  have hPn' : ∀ a b : Fin 2,
      ‖((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b‖ ≤ 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab, sub_zero, norm_zero]
      exact zero_le_one
  have hBn : ∀ (c a b : Fin 2), ‖(Matrix.diagonal fun b : Fin 2 => ((lam (c, b) : ℝ) : ℂ)) a b‖ ≤ 1 := by
    intro c a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam (c, a)).1]
      exact (hlam (c, a)).2
    · rw [Matrix.diagonal_apply_ne _ hab, norm_zero]
      exact zero_le_one
  have hnear : ∀ (s : Fin 4 → S) (p q : Fin 2 × Fin 2),
      ‖(APFTarget.kron (eff (tP (s 0))) (eff (tB 0 (s 1))) +
        APFTarget.kron (1 - eff (tP (s 0))) (eff (tB 1 (s 1))) -
        Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) : M4) p q‖ ≤ 6 * η := by
    intro s p q
    rw [diag_split]
    have hPs : ∀ a b, ‖eff (tP (s 0)) a b -
        (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b‖ ≤ η := fun a b => by
      have := near_norm (η / 2) _ _ (hP (s 0)) a b
      linarith
    have hPs' : ∀ a b, ‖((1 : M2') - eff (tP (s 0))) a b -
        ((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b‖ ≤ η :=
      fun a b => by
        have e : ((1 : M2') - eff (tP (s 0))) a b -
            ((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b =
            -(eff (tP (s 0)) a b -
              (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ)) a b) := by
          simp only [Matrix.sub_apply]
          ring
        rw [e, norm_neg]
        exact hPs a b
    have hBs : ∀ (c : Fin 2) a b, ‖eff (tB c (s 1)) a b -
        (Matrix.diagonal fun b : Fin 2 => ((lam (c, b) : ℝ) : ℂ)) a b‖ ≤ η := fun c a b => by
      have := near_norm (η / 2) _ _ (hBt c (s 1)) a b
      linarith
    have k0 := kron_near _ (eff (tP (s 0))) _ (eff (tB 0 (s 1))) η hη0.le hη1 hPs (hBs 0) hPn (hBn 0) p q
    have k1 := kron_near _ ((1 : M2') - eff (tP (s 0))) _ (eff (tB 1 (s 1))) η hη0.le hη1 hPs' (hBs 1) hPn'
      (hBn 1) p q
    have e : (APFTarget.kron (eff (tP (s 0))) (eff (tB 0 (s 1))) +
        APFTarget.kron (1 - eff (tP (s 0))) (eff (tB 1 (s 1))) -
        (APFTarget.kron (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
            (Matrix.diagonal fun b : Fin 2 => ((lam (0, b) : ℝ) : ℂ)) +
          APFTarget.kron ((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
            (Matrix.diagonal fun b : Fin 2 => ((lam (1, b) : ℝ) : ℂ))) : M4) p q =
        (APFTarget.kron (eff (tP (s 0))) (eff (tB 0 (s 1))) p q -
          APFTarget.kron (Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
            (Matrix.diagonal fun b : Fin 2 => ((lam (0, b) : ℝ) : ℂ)) p q) +
        (APFTarget.kron (1 - eff (tP (s 0))) (eff (tB 1 (s 1))) p q -
          APFTarget.kron ((1 : M2') - Matrix.diagonal fun a : Fin 2 => (((if a = 0 then 1 else 0 : ℝ)) : ℂ))
            (Matrix.diagonal fun b : Fin 2 => ((lam (1, b) : ℝ) : ℂ)) p q) := by
      simp only [Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- the two bounds
  have hsum := carriers_sum_one sem meets t
  have hb1 : ∀ i j : Fin 2 × Fin 2,
      ‖(∑ q, (carrierK4 t q)ᴴ * ((APFTarget.kron (eff (tP (leafEndM t q.1 0))) (eff (tB 0 (leafEndM t q.1 1))) +
        APFTarget.kron (1 - eff (tP (leafEndM t q.1 0))) (eff (tB 1 (leafEndM t q.1 1)))) -
        Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ))) * carrierK4 t q : M4) i j‖ ≤ 4 * (6 * η) :=
    fun i j => sandwich_small (carrierK4 t) _ hsum (6 * η) (by positivity) (fun q a b => hnear _ a b) i j
  have hdual : ∀ i j : Fin 2 × Fin 2,
      ‖(∑ q, (carrierK4 t q)ᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * carrierK4 t q -
        Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q : M4) i j‖ ≤
      ε / 64 * ∑ a, ∑ b, ‖(Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) : M4) a b‖ :=
    fun i j => dual_near (carrierK4 t) Q _ (ε / 64) (fun ρ a b => by
      have := ht ρ a b
      rwa [ct_eq] at this) i j
  have hDsum : ∑ a, ∑ b, ‖(Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) : M4) a b‖ ≤ 16 := by
    calc ∑ a, ∑ b, ‖(Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) : M4) a b‖
        ≤ ∑ _a : Fin 2 × Fin 2, ∑ _b : Fin 2 × Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
          by_cases hab : a = b
          · subst hab
            rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam a).1]
            exact (hlam a).2
          · rw [Matrix.diagonal_apply_ne _ hab, norm_zero]
            exact zero_le_one
      _ = 16 := by simp; norm_num
  intro k l
  have hsplit : (helpersInᴴ * fullEff (graftL t DT) 1 * helpersIn : M4) (corners.symm k) (corners.symm l) -
      E k l =
      (∑ q, (carrierK4 t q)ᴴ * ((APFTarget.kron (eff (tP (leafEndM t q.1 0))) (eff (tB 0 (leafEndM t q.1 1))) +
        APFTarget.kron (1 - eff (tP (leafEndM t q.1 0))) (eff (tB 1 (leafEndM t q.1 1)))) -
        Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ))) * carrierK4 t q : M4) (corners.symm k) (corners.symm l) +
      (∑ q, (carrierK4 t q)ᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * carrierK4 t q -
        Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q : M4) (corners.symm k) (corners.symm l) := by
    have eE : E k l = (Qᴴ * Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) * Q : M4) (corners.symm k)
        (corners.symm l) := by
      rw [← hEQ, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hgraft, eE]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    show _ = _
    simp only [carrierK4]
    ring
  have hnorm : ‖(helpersInᴴ * fullEff (graftL t DT) 1 * helpersIn : M4) (corners.symm k) (corners.symm l) -
      E k l‖ < ε := by
    rw [hsplit]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have a1 := hb1 (corners.symm k) (corners.symm l)
    have a2 := hdual (corners.symm k) (corners.symm l)
    have a3 : ε / 64 * ∑ a, ∑ b, ‖(Matrix.diagonal (fun p => ((lam p : ℝ) : ℂ)) : M4) a b‖ ≤ ε / 64 * 16 :=
      mul_le_mul_of_nonneg_left hDsum (by positivity)
    linarith
  rw [Matrix.of_apply]
  exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm, lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm⟩

/-- **The effect clause on rank four, with meetings read.** On the joint fragment's named representation. -/
theorem the_effect_clause_on_rank_four_with_meetings_read
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (hE2 : ∀ (x : S) (F : M2'), APFTarget.PosContraction F → ∀ ε : ℝ, 0 < ε →
      ∃ t : Tree A sem x, APFTarget.Near ε (eff t) F)
    (s0 : Fin 4 → S) (h0 : Inv s0) (E : Matrix (Fin 4) (Fin 4) ℂ) (hE : APFTarget.PosContraction E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : (jointFragment sem meets s0).Ef,
      APFTarget.Near ε (Matrix.of fun k l => jointEffOp x.1 x.2 (corners.symm k) (corners.symm l)) E := by
  obtain ⟨T, hT⟩ := every_positive_contraction_on_rank_four_is_near_the_effect_of_a_labelled_tree sem meets Inv
    hleft hright hcz hE2 s0 h0 E hE ε hε
  refine ⟨⟨bare T, fun l => decide (labelOf T l = 1)⟩, ?_⟩
  show APFTarget.Near ε (Matrix.of fun k l =>
    jointEffOp (bare T) (fun l => decide (labelOf T l = 1)) (corners.symm k) (corners.symm l)) E
  rw [joint_effect_of_a_labelled_tree]
  exact hT

/-- **The effect clause on rank four, with meetings held or read.** The same labelled tree, act for act, in the
world whose meetings are held or read. -/
theorem the_effect_clause_on_rank_four_with_meetings_held_or_read
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (Inv : (Fin 4 → S) → Prop)
    (hleft : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1))
    (hright : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V))
    (hcz : ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM)
    (hE2 : ∀ (x : S) (F : M2'), APFTarget.PosContraction F → ∀ ε : ℝ, 0 < ε →
      ∃ t : Tree A sem x, APFTarget.Near ε (eff t) F)
    (s0 : Fin 4 → S) (h0 : Inv s0) (E : Matrix (Fin 4) (Fin 4) ℂ) (hE : APFTarget.PosContraction E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : (jointFragmentH sem meets s0).Ef,
      APFTarget.Near ε (Matrix.of fun k l => jointEffOpH x.1 x.2 (corners.symm k) (corners.symm l)) E := by
  obtain ⟨T, hT⟩ := every_positive_contraction_on_rank_four_is_near_the_effect_of_a_labelled_tree sem meets Inv
    hleft hright hcz hE2 s0 h0 E hE ε hε
  refine ⟨⟨bare (heldL T), fun l => decide (labelOf (heldL T) l = 1)⟩, ?_⟩
  show APFTarget.Near ε (Matrix.of fun k l =>
    jointEffOpH (bare (heldL T)) (fun l => decide (labelOf (heldL T) l = 1)) (corners.symm k) (corners.symm l)) E
  rw [held_joint_effect_of_a_labelled_tree, fullEff_heldL]
  exact hT

end TheClause

end APFSib.JointEffThm
