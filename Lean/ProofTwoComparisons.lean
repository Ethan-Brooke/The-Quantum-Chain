/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofOneStatement

/-!
**With the fourth condition, two comparisons are kept, and no more:** how far two states agree, and
how far the one agrees with the other a common step on. On strips these are the two parts of the
overlap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
namespace Paper50.Bridge.Relation

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A sequence of moves acts on the signs by an orthogonal matrix with entries 0, 1 and -1. -/
theorem as_matrix {C : Machine J} (h1 : C.Reversibility) (every : ∀ o, ∃ x, C.read x = o) (w : List C.Move) :
    ∃ M : Matrix J J ℝ, (∀ x, sign (C.read (C.run w x)) = M *ᵥ sign (C.read x)) ∧ Mᵀ * M = 1 ∧ ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1 := by
  have keep : ∀ x y, sign (C.read (C.run w x)) ⬝ᵥ sign (C.read (C.run w y)) = sign (C.read x) ⬝ᵥ sign (C.read y) := by
    have k := (c1 C).1 h1
    simp only [Kept, compare, one_mulVec] at k
    induction w with
    | nil => exact fun x y => rfl
    | cons s w ih => exact fun x y => (ih (C.act s x) (C.act s y)).trans (k s x y)
  choose st hst using every
  let col : J → J → ℝ := fun j => (1 / 2 : ℝ) • (sign (C.read (C.run w (st top))) - sign (C.read (C.run w (st (but j)))))
  let M : Matrix J J ℝ := fun i j => col j i
  have Mv : ∀ v, M *ᵥ v = ∑ j, v j • col j := fun v => by funext i; simp [M, mulVec, dotProduct, mul_comm]
  have left : ∀ v y, (M *ᵥ v) ⬝ᵥ sign (C.read (C.run w y)) = v ⬝ᵥ sign (C.read y) := fun v y => by
    conv_rhs => rw [sums v]
    rw [Mv]
    simp only [sum_dotProduct, smul_dotProduct, col, sub_dotProduct, keep, hst, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have both : ∀ v u, (M *ᵥ v) ⬝ᵥ (M *ᵥ u) = v ⬝ᵥ u := fun v u => by
    conv_rhs => rw [sums u]
    rw [Mv u]
    simp only [dotProduct_sum, dotProduct_smul, col, dotProduct_sub, left, hst, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨M, fun x => ?_, ?_, fun i j => ?_⟩
  · refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, keep, left, both, dotProduct_comm (sign _) (M *ᵥ _), left]; ring
  · refine Matrix.ext fun a b => ?_
    have := both (Pi.single b 1) (Pi.single a 1)
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm] at this
    simpa [Matrix.one_apply, Pi.single_apply, mulVec_single, eq_comm] using (congrArg id this)
  · simp only [M, col, sign, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> norm_num

theorem by_signs {A B : Matrix J J ℝ} (h : ∀ o : J → Bool, A *ᵥ sign o = B *ᵥ sign o) : A = B := by
  have : ∀ v, A *ᵥ v = B *ᵥ v := fun v => by
    rw [sums v]; simp only [mulVec_sum, mulVec_smul, mulVec_sub, h]
  ext i j; simpa using congrFun (this (Pi.single j 1)) i

theorem by_pairs {A B : Matrix J J ℝ} (h : ∀ o o' : J → Bool, sign o ⬝ᵥ (A *ᵥ sign o') = sign o ⬝ᵥ (B *ᵥ sign o')) : A = B := by
  refine by_signs fun o' => sub_eq_zero.1 (dotProduct_eq_zero _ fun v => ?_)
  rw [dotProduct_comm, sums v]
  simp only [sum_dotProduct, smul_dotProduct, sub_dotProduct, dotProduct_sub, h, sub_self]

theorem squares {M : Matrix J J ℝ} (h : Mᵀ * M = 0) : M = 0 := by
  ext i j
  have d := congrFun (congrFun h j) j
  simp only [mul_apply, transpose_apply, Matrix.zero_apply] at d
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (M i j)).1 d i (Finset.mem_univ i))

/-- **What is kept is the overlap, and it has two parts.** -/
theorem two_comparisons {C : Machine J} {w : List C.Move} (h1 : C.Reversibility) (h2 : C.Reachability) (h3 : C.UniqueComparison) (h4 : C.Common w)
    {B : Matrix J J ℝ} (kept : Kept C B) :
    ∃ a b : ℝ, ∀ x y, compare B (C.read x) (C.read y) = a * compare 1 (C.read x) (C.read y) + b * compare 1 (C.read x) (C.read (C.run w y)) := by
  have every : ∀ o, ∃ x, C.read x = o := fun o => by obtain ⟨⟨x⟩, h⟩ := h2; exact ⟨_, (h x o).choose_spec⟩
  have one := (c3 C).1 h3
  obtain ⟨T, hT, TtT, ent⟩ := as_matrix h1 every w
  have TTt : T * Tᵀ = 1 := mul_eq_one_comm.1 TtT
  -- what is kept goes with every move
  have goes : ∀ (A : Matrix J J ℝ), Kept C A → ∀ s, ∀ M : Matrix J J ℝ, (∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x)) → Mᵀ * A * M = A := fun A hA s M hM => by
    refine by_pairs fun o o' => ?_
    obtain ⟨x, rfl⟩ := every o; obtain ⟨y, rfl⟩ := every o'
    have := hA s x y
    simp only [compare, hM] at this
    rw [← this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Mᵀ, vecMul_transpose]
  have kept_of : ∀ (A : Matrix J J ℝ), (∀ s, ∀ M : Matrix J J ℝ, (∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x)) → Mᵀ * M = 1 → Mᵀ * A * M = A) → Kept C A := fun A hA s x y => by
    obtain ⟨M, hM, MtM, -⟩ := as_matrix h1 every [s]
    have hM' : ∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x) := hM
    have := hA s M hM' MtM
    simp only [compare, hM']
    conv_rhs => rw [← this]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Mᵀ, vecMul_transpose]
  -- the common step goes with every move
  have comm : ∀ s, ∀ M : Matrix J J ℝ, (∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x)) → T * M = M * T := fun s M hM => by
    refine by_signs fun o => ?_
    obtain ⟨x, rfl⟩ := every o
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← hT, ← hT, ← hM, h4.1]
  have commt : ∀ s, ∀ M : Matrix J J ℝ, (∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x)) → Tᵀ * M = M * Tᵀ := fun s M hM => by
    calc Tᵀ * M = Tᵀ * (M * T) * Tᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, TTt, Matrix.mul_one]
      _ = M * Tᵀ := by rw [← comm s M hM, ← Matrix.mul_assoc, TtT, Matrix.one_mul]
  have keptT : Kept C (T + Tᵀ) := kept_of _ fun s M hM MtM => by
    rw [Matrix.mul_assoc, Matrix.add_mul, comm s M hM, commt s M hM, ← Matrix.mul_add, ← Matrix.mul_assoc, MtM, Matrix.one_mul]
  obtain ⟨c, hc⟩ := one _ (by rw [transpose_add, transpose_transpose, add_comm]) keptT
  -- it is a quarter cycle: a half cycle on, every sign is turned over
  have c0 : c = 0 := by
    by_cases ne : Nonempty J
    · obtain ⟨j⟩ := ne
      have d := congrFun (congrFun hc j) j
      simp at d
      have cases3 : c = 0 ∨ T + Tᵀ = 2 • (1 : Matrix J J ℝ) ∨ T + Tᵀ = (-2 : ℝ) • (1 : Matrix J J ℝ) := by
        rcases ent j j with h | h | h
        · left; linarith
        · right; left; rw [hc, show c = 2 by linarith]; ext a b; simp
        · right; right; rw [hc, show c = -2 by linarith]
      rcases cases3 with h | h | h
      · exact h
      · exfalso; refine h4.2.1 fun x => sign_inj ?_
        have z : (T - 1)ᵀ * (T - 1) = 0 := by
          rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, TtT, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
          have : (1 : Matrix J J ℝ) - Tᵀ - (T - 1) = 2 • 1 - (T + Tᵀ) := by rw [two_smul]; abel
          rw [this, h, sub_self]
        have z' : T - 1 = 0 := by
          have := squares z; exact this
        rw [hT, sub_eq_zero.1 z', one_mulVec]
      · exfalso; refine h4.2.2 fun x j => ?_
        have z : (T + 1)ᵀ * (T + 1) = 0 := by
          rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, TtT, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
          have : (1 : Matrix J J ℝ) + Tᵀ + (T + 1) = (2 : ℝ) • 1 + (T + Tᵀ) := by rw [two_smul]; abel
          rw [this, h, ← add_smul]; simp
        have z' : T + 1 = 0 := by
          have := squares z; exact this
        have t : T = -1 := eq_neg_of_add_eq_zero_left z'
        have := congrFun (hT x) j
        rw [t] at this; simp only [neg_mulVec, one_mulVec, Pi.neg_apply, sign] at this
        cases h1 : C.read (C.run w x) j <;> cases h2 : C.read x j <;> simp [h1, h2] at this ⊢ <;> norm_num at this
    · exfalso; exact h4.2.1 fun x => funext fun j => (ne ⟨j⟩).elim
  have Tt : Tᵀ = -T := by rw [c0, zero_smul] at hc; exact eq_neg_of_add_eq_zero_right hc
  have TT : T * T = -1 := by have := TtT; rw [Tt, Matrix.neg_mul] at this; rw [← this, neg_neg]
  -- a kept comparison is the same with the two states exchanged, or turns over, or a sum of such
  have keptt : Kept C Bᵀ := fun s x y => by
    have := kept s y x
    have flip : ∀ o o' : J → Bool, compare Bᵀ o o' = compare B o' o := fun o o' => by
      simp only [compare]; rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [flip, flip, this]
  have add : ∀ A A' : Matrix J J ℝ, ∀ r : ℝ, Kept C A → Kept C A' → Kept C (A + r • A') := fun A A' r hA hA' s x y => by
    have := hA s x y; have := hA' s x y
    simp only [compare, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] at *
    simp only [*]
  obtain ⟨a, ha⟩ := one (B + (1 : ℝ) • Bᵀ) (by simp [add_comm]) (add _ _ _ kept keptt)
  have keptA := add _ _ (-1) kept keptt
  set A := B + (-1 : ℝ) • Bᵀ with hA
  have anti : Aᵀ = -A := by rw [hA]; simp
  -- it goes with the common step
  have AT : A * T = T * A := by
    have : ∀ (v : List C.Move) M, (∀ x, sign (C.read (C.run v x)) = M *ᵥ sign (C.read x)) → Mᵀ * A * M = A := fun v M hM => by
      refine by_pairs fun o o' => ?_
      obtain ⟨x, rfl⟩ := every o; obtain ⟨y, rfl⟩ := every o'
      have k : ∀ (v : List C.Move) x y, compare A (C.read (C.run v x)) (C.read (C.run v y)) = compare A (C.read x) (C.read y) := fun v => by
        induction v with
        | nil => exact fun x y => rfl
        | cons s v ih => exact fun x y => (ih (C.act s x) (C.act s y)).trans (keptA s x y)
      have := k v x y
      simp only [compare, hM] at this
      rw [← this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Mᵀ, vecMul_transpose]
    have h := this w T hT
    calc A * T = T * Tᵀ * (A * T) := by rw [TTt, Matrix.one_mul]
      _ = T * (Tᵀ * A * T) := by simp only [Matrix.mul_assoc]
      _ = T * A := by rw [h]
  obtain ⟨b, hb⟩ := one (A * T) (by rw [transpose_mul, anti, Tt, neg_mul_neg, AT]) (kept_of _ fun s M hM MtM => by
    have := goes A keptA s M hM
    calc Mᵀ * (A * T) * M = Mᵀ * A * (T * M) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * A * M * T := by rw [comm s M hM]; simp only [Matrix.mul_assoc]
      _ = A * T := by rw [this])
  have Ab : A = (-b) • T := by
    have := congrArg (· * T) hb
    simp only [Matrix.mul_assoc, TT, Matrix.mul_neg, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
    rw [neg_smul, ← this, neg_neg]
  have whole : B = (a / 2) • 1 + (-b / 2) • T := by
    have e1 : B = (1 / 2 : ℝ) • (B + (1 : ℝ) • Bᵀ) + (1 / 2 : ℝ) • A := by rw [hA]; ext i j; simp; ring
    rw [e1, ha, Ab, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
  refine ⟨a / 2, -b / 2, fun x y => ?_⟩
  simp only [compare, one_mulVec, hT]
  conv_lhs => rw [whole]
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

end Paper50.Bridge.Relation
