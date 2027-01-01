/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhatAStripShows

/-!
# The relative frequency at a strip depends on one row of the operation

Let a course `X` result from a course `b` by operations and further strips, without a question (`Done b X`). Each strip
of `X` is then a linear combination of the strips of `b`, and its coefficients form a row of Gaussian integers
(`Tells`).

* `turn_elsewhere`: if two lossless operations with the same multiplier have the same row at the strip `c`, then each can
  be followed by a lossless operation on the other strips such that the results are equal.
* `same_row_exact`, `same_row`: consequently, if the rows of two strips are equal up to normalization, the relative
  frequencies at these strips are equal.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G pattern pattern_does pattern_loses_nothing pattern_leaves num_mul num_add num_zero num_sum num_nat NothingLost)
open Classical

variable {n m : ℕ}

/-! ## Operations on the other strips -/

/-- The squared modulus of a Gaussian integer. -/
def norm2 (w : G) : ℤ := w.re * w.re + w.im * w.im
theorem norm2_nonneg (w : G) : 0 ≤ norm2 w := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
theorem star_mul_sq (w : G) : star w * w = ((norm2 w : ℤ) : G) := Minimal.Stages.Own.num_star_mul w
theorem norm2_zero {w : G} (h : norm2 w = 0) : w = 0 := by
  unfold norm2 at h
  have a : w.re = 0 := by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  have b : w.im = 0 := by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  exact Zsqrtd.ext a b

/-- The matrix formed by the products of the entries of a row with the conjugates of its entries. -/
def outer (r : Fin n → G) : Matrix (Fin n) (Fin n) G := fun a b => star (r a) * r b
def size (r : Fin n → G) : ℤ := ∑ a, norm2 (r a)
theorem size_nonneg (r : Fin n → G) : 0 ≤ size r := Finset.sum_nonneg fun _ _ => norm2_nonneg _
theorem size_is (r : Fin n → G) : ∑ a, r a * star (r a) = ((size r : ℤ) : G) := by
  rw [size, Int.cast_sum]; exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, star_mul_sq]
theorem outer_outer (r : Fin n → G) : outer r * outer r = ((size r : ℤ) : G) • outer r := by
  ext1 a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ← size_is, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by simp only [outer]; ring
theorem outer_star (r : Fin n → G) : (outer r)ᴴ = outer r := by ext1 a b; simp [outer, mul_comm]
theorem table_outer {T : ℕ} (R : Matrix (Fin T) (Fin n) G) : Rᴴ * R = ∑ i, outer (R i) := by
  ext1 a b; rw [Matrix.mul_apply, Matrix.sum_apply]; rfl

/-- Let the Gram matrix of `P` be `M` minus the product of a row with itself. This is the squared norm of the image of
that row. -/
theorem through {T : ℕ} (P : Matrix (Fin T) (Fin n) G) (ρ : Fin n → G) {M : ℕ} (h : Pᴴ * P = (M : G) • (1 : Matrix (Fin n) (Fin n) G) - outer ρ) :
    ∑ i, norm2 (∑ a, P i a * star (ρ a)) = M * size ρ - size ρ * size ρ := by
  have t : ((∑ i, norm2 (∑ a, P i a * star (ρ a)) : ℤ) : G) = ∑ a, ∑ b, ρ a * (Pᴴ * P) a b * star (ρ b) := by
    rw [Int.cast_sum]
    have one : ∀ i, ((norm2 (∑ a, P i a * star (ρ a)) : ℤ) : G) = ∑ a, ∑ b, ρ a * star (P i a) * (P i b * star (ρ b)) := fun i => by
      rw [← star_mul_sq, star_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [star_mul', star_star]; ring
    rw [Finset.sum_congr rfl fun i _ => one i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_apply]; ring
  have u : ∑ a, ∑ b, ρ a * (Pᴴ * P) a b * star (ρ b) = (M : G) * (size ρ : ℤ) - (size ρ : ℤ) * (size ρ : ℤ) := by
    rw [h, ← size_is]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, outer, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring) (by simp)]; simp; ring
    · rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have : ((∑ i, norm2 (∑ a, P i a * star (ρ a)) : ℤ) : G) = ((M * size ρ - size ρ * size ρ : ℤ) : G) := by rw [t, u]; push_cast; ring
  exact_mod_cast this

theorem size_le {T : ℕ} (P : Matrix (Fin T) (Fin n) G) (ρ : Fin n → G) {M : ℕ} (M0 : 0 < M) (h : Pᴴ * P = (M : G) • (1 : Matrix (Fin n) (Fin n) G) - outer ρ) : size ρ ≤ M := by
  have p : 0 ≤ M * size ρ - size ρ * size ρ := through P ρ h ▸ Finset.sum_nonneg fun i _ => norm2_nonneg _
  by_contra no
  push Not at no
  have : 0 < size ρ := lt_trans (by exact_mod_cast M0) no
  nlinarith

/-- There is one Hermitian matrix `J` such that `P * J * (Pᴴ * P)` is a positive multiple of `P`, for every `P` with
this Gram matrix. -/
theorem way_back (ρ : Fin n → G) (M : ℕ) (M0 : 0 < M) : ∃ (l : ℕ) (J : Matrix (Fin n) (Fin n) G), Jᴴ = J ∧
    ∀ {T : ℕ} (P : Matrix (Fin T) (Fin n) G), Pᴴ * P = (M : G) • (1 : Matrix (Fin n) (Fin n) G) - outer ρ → 0 < l ∧ P * J * (Pᴴ * P) = (l : G) • P := by
  by_cases e : size ρ = M
  · refine ⟨M, 1, by simp, fun P h => ⟨M0, ?_⟩⟩
    have z : ∀ i, ∑ a, P i a * star (ρ a) = 0 := by
      have s := through P ρ h
      rw [e, sub_self] at s
      exact fun i => norm2_zero ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => norm2_nonneg _).1 s i (Finset.mem_univ i))
    rw [Matrix.mul_one, h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    have : P * outer ρ = 0 := by
      ext1 i b; rw [Matrix.mul_apply]
      have := congrArg (· * ρ b) (z i)
      simp only [Finset.sum_mul, zero_mul] at this
      rw [Matrix.zero_apply, ← this]; exact Finset.sum_congr rfl fun a _ => by simp only [outer]; ring
    rw [this, sub_zero]
  · refine ⟨(M * (M - size ρ)).toNat, ((M : G) - (size ρ : ℤ)) • 1 + outer ρ, ?_, fun P h => ?_⟩
    · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, outer_star]; simp
    · have le := size_le P ρ M0 h
      have lt : 0 < (M : ℤ) * (M - size ρ) := mul_pos (by exact_mod_cast M0) (by omega)
      refine ⟨by omega, ?_⟩
      have c : (((M * (M - size ρ)).toNat : ℕ) : G) = (M : G) * (M - (size ρ : ℤ)) := by
        have : (((M * (M - size ρ)).toNat : ℕ) : ℤ) = M * (M - size ρ) := Int.toNat_of_nonneg lt.le
        rw [← Int.cast_natCast, this]; push_cast; ring
      have j : (((M : G) - (size ρ : ℤ)) • (1 : Matrix (Fin n) (Fin n) G) + outer ρ) * (Pᴴ * P) = ((M : G) * (M - (size ρ : ℤ))) • 1 := by
        rw [h, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, outer_outer]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        module
      rw [Matrix.mul_assoc, j, c, Matrix.mul_smul, Matrix.mul_one]

/-- **Operations on the other strips.** Two matrices with the same row at `c` and the same multiplier are related by a
lossless operation that does not touch `c`. -/
theorem turn_elsewhere {T : ℕ} (R' : Matrix (Fin T) (Fin n) G) (c : Fin T) (M : ℕ) (M0 : 0 < M) (h' : R'ᴴ * R' = (M : G) • (1 : Matrix (Fin n) (Fin n) G)) :
    ∃ l : ℕ, 0 < l ∧ ∀ (R : Matrix (Fin T) (Fin n) G) (x : G), (star x * x) • (Rᴴ * R) = (M : G) • (1 : Matrix (Fin n) (Fin n) G) → (∀ a, x * R c a = R' c a) →
      ∃ K : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) G, Kᴴ * K = (star x * x * (l * l)) • 1 ∧
        (∀ s, s ≠ .inl c → K s (.inl c) = 0 ∧ K (.inl c) s = 0) ∧
        (∀ i a, ∑ j, K (.inl i) (.inl j) * R j a = if i = c then l * R' c a else 0) ∧
        (∀ i a, ∑ j, K (.inr i) (.inl j) * R j a = if i = c then 0 else l * R' i a) := by
  let cut : Matrix (Fin T) (Fin n) G → Matrix (Fin T) (Fin n) G := fun R i a => if i = c then 0 else R i a
  have cut_is : ∀ R : Matrix (Fin T) (Fin n) G, (cut R)ᴴ * cut R = Rᴴ * R - outer (R c) := fun R => by
    rw [table_outer, table_outer, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have e : outer (cut R c) = 0 := by ext1 a b; simp [outer, cut]
    rw [e, zero_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i hi => by ext1 a b; simp [outer, cut, (Finset.mem_erase.1 hi).1]
  obtain ⟨l, J, hJ, back⟩ := way_back (R' c) M M0
  have q := back (cut R') (by rw [cut_is, h'])
  refine ⟨l, q.1, fun R x hx row => ?_⟩
  let P : Matrix (Fin T) (Fin n) G := cut (x • R)
  let Q : Matrix (Fin T) (Fin n) G := cut R'
  let L : G := l
  have sL : star L = L := by simp [L]
  have hP : Pᴴ * P = (M : G) • (1 : Matrix (Fin n) (Fin n) G) - outer (R' c) := by
    refine (cut_is _).trans ?_
    congr 1
    · rw [← hx, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · congr 1; funext a; exact row a
  have hQ : Qᴴ * Q = (M : G) • (1 : Matrix (Fin n) (Fin n) G) - outer (R' c) := (cut_is R').trans (by rw [h'])
  have p1 : P * J * (Pᴴ * P) = L • P := (back P hP).2
  have q1 : Q * J * (Qᴴ * Q) = L • Q := q.2
  have pq : P * J * (Qᴴ * Q) = L • P := by rw [hQ, ← hP]; exact p1
  have qp : Q * J * (Pᴴ * P) = L • Q := by rw [hP, ← hQ]; exact q1
  let W : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) G := fromBlocks (L • 1 - P * J * Pᴴ) (P * J * Qᴴ) (Q * J * Pᴴ) (L • 1 - Q * J * Qᴴ)
  have WW : Wᴴ = W := by
    simp only [W, fromBlocks_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, hJ, sL, Matrix.mul_assoc]
  have a1 : ∀ (A B C : Matrix (Fin T) (Fin n) G), A * J * Cᴴ * (C * J * Bᴴ) = (A * J * (Cᴴ * C)) * (J * Bᴴ) := fun A B C => by simp only [Matrix.mul_assoc]
  have sqW : W * W = (L * L) • 1 := by
    rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply]
    congr 1
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a1 P P P, a1 P P Q, p1, pq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
    · rw [Matrix.sub_mul, Matrix.mul_sub, a1 P Q P, a1 P Q Q, p1, pq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
    · rw [Matrix.sub_mul, Matrix.mul_sub, a1 Q P P, a1 Q P Q, qp, q1]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a1 Q Q P, a1 Q Q Q, qp, q1]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
  have Pc : ∀ a, P c a = 0 := fun a => by simp [P, cut]
  have Qc : ∀ a, Q c a = 0 := fun a => by simp [Q, cut]
  have row0 : ∀ (A B : Matrix (Fin T) (Fin n) G), (∀ a, A c a = 0) → ∀ j, (A * J * Bᴴ) c j = 0 := fun A B h j => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_eq_zero fun a _ => by rw [h, zero_mul]
  have col0 : ∀ (A B : Matrix (Fin T) (Fin n) G), (∀ a, B c a = 0) → ∀ j, (A * J * Bᴴ) j c = 0 := fun A B h j => by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun a _ => by rw [Matrix.conjTranspose_apply, h, star_zero, mul_zero]
  have PR : ∀ (A : Matrix (Fin T) (Fin n) G) i a, ∑ j, x * (A * J * Pᴴ) i j * R j a = (A * J * (Pᴴ * P)) i a := fun A i a => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = c
    · subst h; rw [col0 A P Pc, Pc]; ring
    · simp only [P, cut, if_neg h, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨x • W, ?_, fun s hs => ?_, fun i a => ?_, fun i a => ?_⟩
  · rw [Matrix.conjTranspose_smul, WW, Matrix.smul_mul, Matrix.mul_smul, sqW, smul_smul, smul_smul]
  · rcases s with i | i
    · have ic : i ≠ c := fun e => hs (by rw [e])
      simp only [Matrix.smul_apply, W, fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_neg ic, if_neg ic.symm, col0 P P Pc, row0 P P Pc]; simp
    · simp only [Matrix.smul_apply, W, fromBlocks_apply₂₁, fromBlocks_apply₁₂, col0 Q P Pc, row0 P Q Pc]; simp
  · have e : ∀ j, (x • W) (.inl i) (.inl j) * R j a = L * (if i = j then x * R j a else 0) - x * (P * J * Pᴴ) i j * R j a := fun j => by
      simp only [Matrix.smul_apply, W, fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => e j]
    simp only [Finset.sum_sub_distrib, PR, p1, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = c
    · subst h; rw [Pc, if_pos rfl, row]; ring
    · rw [if_neg h]; simp [P, cut, h]
  · have e : ∀ j, (x • W) (.inr i) (.inl j) * R j a = x * (Q * J * Pᴴ) i j * R j a := fun j => by
      simp only [Matrix.smul_apply, W, fromBlocks_apply₂₁, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => e j]
    simp only [PR, qp, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = c
    · subst h; rw [Qc, if_pos rfl, mul_zero]
    · rw [if_neg h]; simp [Q, cut, h, L]

/-! ## Continuations of a course without a question -/

/-- `X` results from `b` by operations and further strips, without a question. -/
inductive Done (b : Course n) : ∀ {m : ℕ}, Course m → Prop
  | now : Done b b
  | ways {m : ℕ} {X : Course m} (S : CoherentSum m) (ne : S ≠ []) (free : S.NoLoss) : Done b X → Done b (X.ways S)
  | room {m : ℕ} {X : Course m} (r : Fin (m + 1)) : Done b X → Done b (X.room r)

/-- The same, with one strip followed: every way at `d` comes from a way at `c`. Ways can be copied and advanced by
steps. -/
inductive Keeps (b : Course n) (c : Fin n) : ∀ {m : ℕ}, Course m → Fin m → Prop
  | now : Keeps b c b c
  | ways {m : ℕ} {X : Course m} {e d : Fin m} (F : List (Doing m)) (ne : F ≠ []) (free : (ops F).NoLoss) (at_d : ∀ P ∈ F, P.src d = e) : Keeps b c X e → Keeps b c (X.ways (ops F)) d
  | room {m : ℕ} {X : Course m} {e : Fin m} (r : Fin (m + 1)) : Keeps b c X e → Keeps b c (X.room r) (r.succAbove e)

section
variable {b : Course n} {k : ℕ} {Y : Finset ℕ}

theorem Ok.does {X : Course n} (h : Ok X k Y) {S : CoherentSum n} (ne : S ≠ []) (free : S.NoLoss) : Ok (X.ways S) k Y := by
  have p : Proper (X.ways S) := ⟨h.proper, ne, free⟩
  have i := ids_ways X ne
  exact ⟨p, (left_ways p).2 h.left, by rw [i]; exact h.new, by rw [i]; exact h.page⟩

theorem Done.trans {j : ℕ} {X : Course m} {V : Course j} (d : Done b X) (e : Done X V) : Done b V := by
  induction e with
  | now => exact d
  | ways F ne free _ ih => exact .ways F ne free ih
  | room r _ ih => exact .room r ih
theorem Done.ok {X : Course m} (d : Done b X) (o : Ok b k Y) : Ok X k Y := by
  induction d with
  | now => exact o
  | ways F ne free _ ih => exact ih.does ne free
  | room r _ ih => exact ih.room r
theorem Done.names {X : Course m} (d : Done b X) : ids (act X) = ids (act b) := by
  induction d with
  | now => rfl
  | ways F ne free _ ih => exact (ids_ways _ ne).trans ih
  | room r _ ih => exact ih

/-- The pages that occur are those of `b`. -/
theorem Done.pages {X : Course m} (d : Done b X) (Z : Finset ℕ) : (∃ c, There (draw (act X)) Z c) ↔ ∃ c, There (draw (act b)) Z c := by
  induction d with
  | now => exact Iff.rfl
  | @ways m X S ne free _ ih =>
    refine Iff.trans ?_ ih
    constructor
    · rintro ⟨c, w, hw, rfl, -⟩
      obtain ⟨u, -, v, hv, rfl⟩ := (in_several ne w).1 hw
      exact ⟨_, v, hv, (goes_yes u v).symm, rfl⟩
    · rintro ⟨c, v, hv, rfl, -⟩
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil S ne
      exact ⟨_, goes u v, (in_several ne _).2 ⟨u, hu, v, hv, rfl⟩, goes_yes u v, rfl⟩
  | @room m X r _ ih =>
    refine Iff.trans ?_ ih
    constructor
    · rintro ⟨c, v, hv, e, -⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show v ∈ (draw (act X)).map (roomWay r) from hv)
      exact ⟨_, u, hu, e, rfl⟩
    · rintro ⟨c, u, hu, e, -⟩
      exact ⟨_, roomWay r u, List.mem_map_of_mem hu, e, rfl⟩

/-- The relative frequencies of the earlier pages are unchanged. -/
theorem Done.share {X : Course m} (d : Done b X) (o : Ok b k Y) : Sure fun O => (pageShare O X fun Z => Z = Y) = pageShare O b fun Z => Z = Y := by
  induction d with
  | now => exact Sure.always fun _ _ => rfl
  | @ways m X S ne free d ih =>
    have h := d.ok o
    have h' := h.does ne free
    refine ((sure_before (.ways S .now) h'.proper h.left).and ih).mono fun O W a => ?_
    rw [← a.2, ← a.1 fun Z => Z = Y]
    exact pageShare_congr fun x d => by
      have := page_in W h'.proper d
      rw [ids_ways _ ne] at this
      rw [Finset.inter_eq_left.2 this]
  | room r d ih => exact ((page_room (d.ok o) r).and ih).mono fun O _ a => a.1.trans a.2

theorem Keeps.done {c : Fin n} {X : Course m} {d : Fin m} (h : Keeps b c X d) : Done b X := by
  induction h with
  | now => exact .now
  | ways F ne free _ _ ih => exact .ways _ (ops_ne ne) free ih
  | room r _ ih => exact .room r ih
theorem Keeps.trans {j : ℕ} {c : Fin n} {X : Course m} {d : Fin m} {V : Course j} {e : Fin j} (h : Keeps b c X d) (g : Keeps X d V e) : Keeps b c V e := by
  induction g with
  | now => exact h
  | ways F ne free q _ ih => exact .ways F ne free q ih
  | room r _ ih => exact .room r ih

/-- The relative frequency at the strip that is followed is unchanged. -/
theorem Keeps.hit {c : Fin n} {X : Course m} {d : Fin m} (h : Keeps b c X d) (o : Ok b k Y) : Sure fun O => hit O b k c Y = InMarks.hit O X k d Y := by
  induction h with
  | now => exact Sure.always fun _ _ => rfl
  | ways F ne free q g ih => exact (ih.and (hit_move (g.done.ok o) ne free q)).mono fun O _ a => a.1.trans a.2
  | room r g ih => exact (ih.and (hit_room (g.done.ok o) r _)).mono fun O _ a => a.1.trans a.2

theorem draw_several_congr {p q : Act n} (h : draw p = draw q) : ∀ {S : CoherentSum n}, S ≠ [] → draw (several p S) = draw (several q S)
  | [], ne => absurd rfl ne
  | [u], _ => by rw [several, several, draw_way, draw_way, h]
  | u :: v :: S, _ => by rw [several, several, draw, draw, draw_way, draw_way, h, draw_several_congr h (List.cons_ne_nil v S)]

/-- The question can be put at the strip that is followed, before or after. -/
theorem Keeps.asked {c : Fin n} {X : Course m} {d : Fin m} (h : Keeps b c X d) (j : ℕ) :
    ∃ X' : Course m, Done (b.ask j c) X' ∧ draw (act X') = draw (act (X.ask j d)) := by
  induction h with
  | now => exact ⟨_, .now, rfl⟩
  | ways F ne free q _ ih =>
    obtain ⟨X', d', e⟩ := ih
    exact ⟨_, .ways _ (ops_ne ne) free d', (draw_several_congr e (ops_ne ne)).trans (ask_ops ne q _ j)⟩
  | @room m X e r _ ih =>
    obtain ⟨X', d', e'⟩ := ih
    refine ⟨_, .room r d', ?_⟩
    show (draw (act X')).map _ = ((draw (act X)).map _).map _
    rw [e']; show ((draw (act X)).map _).map _ = _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    by_cases q : w.strip = e <;> simp [askWay, roomWay, q]

/-- Each strip of `X` is the linear combination of the strips of `b` that the matrix `P` states. -/
def Tells (b : Course n) (X : Course m) (P : Matrix (Fin m) (Fin n) G) : Prop :=
  ∀ Z s, tally (draw (act X)) Z s = ∑ a, num (P s a) * tally (draw (act b)) Z a

/-- Further strips can be added up to a given number. -/
theorem grow (X : Course m) (T : ℕ) (h : m ≤ T) : ∃ V : Course T, (∀ s, Keeps X s V (Fin.castLE h s)) ∧ (∀ Z (i : Fin m), tally (draw (act V)) Z (Fin.castLE h i) = tally (draw (act X)) Z i) ∧
    (∀ Z (t : Fin T), m ≤ t.val → tally (draw (act V)) Z t = 0) ∧ Done X V := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨X, fun _ => .now, fun _ _ => rfl, fun _ t ht => absurd t.isLt (by omega), .now⟩
  | succ T h ih =>
    obtain ⟨V, d, t1, t2, dd⟩ := ih
    have e : ∀ i : Fin m, Fin.castLE (Nat.le_succ_of_le h) i = (Fin.last T).succAbove (Fin.castLE h i) := fun i => by
      rw [Fin.succAbove_last]; rfl
    refine ⟨V.room (Fin.last T), fun s => by rw [e]; exact (d s).room _, fun Z i => ?_, fun Z t ht => ?_, dd.room _⟩
    · rw [e]; exact ((tally_room (draw (act V)) (Fin.last T) Z).2 _).trans (t1 Z i)
    · refine Fin.lastCases ?_ (fun j => ?_) t (motive := fun t => m ≤ t.val → tally (draw (act (V.room (Fin.last T)))) Z t = 0) ht
      · exact fun _ => (tally_room (draw (act V)) (Fin.last T) Z).1
      · intro hj
        rw [← Fin.succAbove_last]; exact ((tally_room (draw (act V)) (Fin.last T) Z).2 _).trans (t2 Z j hj)

theorem sum_padded {T : ℕ} (h : m ≤ T) {A : Type} [AddCommMonoid A] (g : Fin m → A) : ∑ i : Fin T, (if q : i.val < m then g ⟨i.val, q⟩ else 0) = ∑ i, g i := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp

/-- A given strip can be brought to a given position among more strips, in the first half, with no amplitude in the
second half. -/
theorem placed {X : Course m} {P : Matrix (Fin m) (Fin n) G} (t : Tells b X P) (s : Fin m) {T : ℕ} (hT : m ≤ T) (c : Fin T) :
    ∃ (V : Course (T + T)) (R : Matrix (Fin T) (Fin n) G), Keeps X s V (Fin.castAdd T c) ∧ (∀ Z i, tally (draw (act V)) Z (Fin.castAdd T i) = ∑ a, num (R i a) * tally (draw (act b)) Z a) ∧
      (∀ Z i, tally (draw (act V)) Z (Fin.natAdd T i) = 0) ∧ R c = P s ∧ Rᴴ * R = Pᴴ * P := by
  have hTT : m ≤ T + T := by omega
  obtain ⟨V, dV, t1, t2, -⟩ := grow X (T + T) hTT
  let s' : Fin T := Fin.castLE hT s
  let R0 : Matrix (Fin T) (Fin n) G := fun i => if q : i.val < m then P ⟨i.val, q⟩ else 0
  have r0 : ∀ Z i, tally (draw (act V)) Z (Fin.castAdd T i) = ∑ a, num (R0 i a) * tally (draw (act b)) Z a := fun Z i => by
    by_cases q : i.val < m
    · have e : Fin.castAdd T i = Fin.castLE hTT ⟨i.val, q⟩ := Fin.ext rfl
      rw [e, t1, t]; simp only [R0, dif_pos q]
    · rw [t2 Z _ (by simpa using q)]; simp [R0, dif_neg q, num_zero]
  let F : List (Doing (T + T)) := [⟨Equiv.swap (Fin.castAdd T c) (Fin.castAdd T s'), fun _ => 0⟩]
  have ne : F ≠ [] := by simp [F]
  have free : (ops F).NoLoss := swap_free _ _
  have tF : ∀ Z u, tally (draw (act (V.ways (ops F)))) Z u = tally (draw (act V)) Z (Equiv.swap (Fin.castAdd T c) (Fin.castAdd T s') u) := fun Z u => by
    show tally (draw (several _ _)) Z u = _
    rw [tally_ops ne]; simp [sums, F]
  have inj := Fin.castAdd_injective T T
  have sw : ∀ i, Equiv.swap (Fin.castAdd T c) (Fin.castAdd T s') (Fin.castAdd T i) = Fin.castAdd T (Equiv.swap c s' i) := fun i => by
    by_cases q : i = c
    · subst q; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases q' : i = s'
      · subst q'; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne q q', Equiv.swap_apply_of_ne_of_ne (fun e => q (inj e)) fun e => q' (inj e)]
  have far : ∀ i j : Fin T, Fin.natAdd T i ≠ Fin.castAdd T j := fun i j e => by
    have := congrArg Fin.val e; simp at this; omega
  let R1 : Matrix (Fin T) (Fin n) G := fun i => R0 (Equiv.swap c s' i)
  refine ⟨V.ways (ops F), R1, (dV s).ways F ne free (fun P hP => by rw [List.mem_singleton.1 hP]; exact Equiv.swap_apply_left _ _), fun Z i => by rw [tF, sw, r0], fun Z i => ?_, ?_, ?_⟩
  · rw [tF, Equiv.swap_apply_of_ne_of_ne (far _ _) (far _ _)]
    exact t2 Z _ (by simp; omega)
  · show R0 (Equiv.swap c s' c) = _
    rw [Equiv.swap_apply_left]
    have : s'.val < m := s.isLt
    simp only [R0, dif_pos this]; rfl
  · rw [table_outer, table_outer]
    refine (Equiv.sum_comp (Equiv.swap c s') fun i => outer (R0 i)).trans ?_
    rw [← sum_padded hT]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : i.val < m
    · simp only [R0, dif_pos q]
    · simp only [R0, dif_neg q]; ext1 a b; simp [outer]

/-- The operation of `turn_elsewhere`, performed. -/
theorem turned_there {T : ℕ} {V : Course (T + T)} {R R' : Matrix (Fin T) (Fin n) G} {c : Fin T} {l N : ℕ} (N0 : 0 < N)
    (t1 : ∀ Z i, tally (draw (act V)) Z (Fin.castAdd T i) = ∑ a, num (R i a) * tally (draw (act b)) Z a) (t2 : ∀ Z i, tally (draw (act V)) Z (Fin.natAdd T i) = 0)
    {K : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) G} (free : Kᴴ * K = (N : G) • 1) (alone : ∀ s, s ≠ .inl c → K s (.inl c) = 0 ∧ K (.inl c) s = 0)
    (k1 : ∀ i a, ∑ j, K (.inl i) (.inl j) * R j a = if i = c then l * R' c a else 0) (k2 : ∀ i a, ∑ j, K (.inr i) (.inl j) * R j a = if i = c then 0 else l * R' i a) :
    ∃ V1 : Course (T + T), Keeps V (Fin.castAdd T c) V1 (Fin.castAdd T c) ∧
      (∀ Z i, tally (draw (act V1)) Z (Fin.castAdd T i) = 2 * ∑ a, num (if i = c then l * R' c a else 0) * tally (draw (act b)) Z a) ∧
      (∀ Z i, tally (draw (act V1)) Z (Fin.natAdd T i) = 2 * ∑ a, num (if i = c then 0 else l * R' i a) * tally (draw (act b)) Z a) := by
  let E : Fin T ⊕ Fin T ≃ Fin (T + T) := finSumFinEquiv
  let K' : Fin (T + T) → Fin (T + T) → G := fun s t => K (E.symm s) (E.symm t)
  have hK : ∀ a b, ∑ s, star (K' s a) * K' s b = if a = b then (N : G) else 0 := fun a b => by
    have := congrFun (congrFun free (E.symm a)) (E.symm b)
    rw [Matrix.mul_apply] at this
    rw [Equiv.sum_comp E.symm fun t => star (K t (E.symm a)) * K t (E.symm b)]
    refine this.trans ?_
    rw [Matrix.smul_apply, Matrix.one_apply]; simp only [EmbeddingLike.apply_eq_iff_eq, smul_eq_mul]
    split_ifs <;> simp
  let F := pattern K'
  have lossless : (ops F).NoLoss := (Eighth.loss (ops_agree F)).2 (pattern_loses_nothing N0 hK)
  have ne : F ≠ [] := fun e => by
    have z : ∀ s t, K' s t = 0 := fun s t => by
      have := pattern_does K' (Pi.single t 1) s
      rw [show pattern K' = [] from e] at this
      simp only [sums, List.map_nil, List.sum_nil, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact num_inj (by rw [num_zero]; simpa using this.symm)
    have := hK (Fin.castAdd T c) (Fin.castAdd T c)
    simp only [z, mul_zero, Finset.sum_const_zero, if_true] at this
    exact N0.ne (by exact_mod_cast this)
  have keep : ∀ P ∈ F, P.src (Fin.castAdd T c) = Fin.castAdd T c := pattern_leaves (c := Fin.castAdd T c) fun s hs => by
    have h1 : E.symm (Fin.castAdd T c) = .inl c := finSumFinEquiv_symm_apply_castAdd c
    have h2 : E.symm s ≠ .inl c := fun e => hs (by rw [← h1] at e; exact E.symm.injective e)
    show K _ _ = 0 ∧ K _ _ = 0
    rw [h1]; exact alone _ h2
  have g : ∀ Z u, tally (draw (act (V.ways (ops F)))) Z (E u) = 2 * ∑ a, num (∑ j, K u (.inl j) * R j a) * tally (draw (act b)) Z a := fun Z u => by
    show tally (draw (several _ _)) Z _ = _
    rw [tally_ops ne, pattern_does, ← Equiv.sum_comp E, Fintype.sum_sum_type]
    have a1 : ∀ j, tally (draw (act V)) Z (E (.inl j)) = ∑ a, num (R j a) * tally (draw (act b)) Z a := t1 Z
    have a2 : ∀ j, tally (draw (act V)) Z (E (.inr j)) = 0 := t2 Z
    simp only [K', Equiv.symm_apply_apply, a1, a2, mul_zero, Finset.sum_const_zero, add_zero, num_sum, num_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨V.ways (ops F), .ways F ne lossless keep .now, fun Z i => ?_, fun Z i => ?_⟩
  · refine (g Z (.inl i)).trans ?_; simp only [k1]
  · refine (g Z (.inr i)).trans ?_; simp only [k2]

theorem norm2_mul (v w : G) : norm2 (v * w) = norm2 v * norm2 w := by simp only [norm2, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
theorem norm2_pos {w : G} (h : w ≠ 0) : 0 < norm2 w := lt_of_le_of_ne (norm2_nonneg w) fun e => h (norm2_zero e.symm)
theorem norm2_nat (N : ℕ) : norm2 (N : G) = N * N := by simp [norm2]

/-- **Equal rows give equal relative frequencies.** Here `x` and `x'` are factors that bring the two rows and the two
multipliers into agreement. -/
theorem same_row_exact {m' : ℕ} {X : Course m} {X' : Course m'} {P : Matrix (Fin m) (Fin n) G} {P' : Matrix (Fin m') (Fin n) G} (o : Ok b k Y) (d : Done b X) (d' : Done b X')
    (t : Tells b X P) (t' : Tells b X' P') {x x' : G} {M : ℕ} (x0 : x ≠ 0) (x0' : x' ≠ 0) (M0 : 0 < M) (h : (star x * x) • (Pᴴ * P) = (M : G) • 1) (h' : (star x' * x') • (P'ᴴ * P') = (M : G) • 1)
    {s : Fin m} {s' : Fin m'} (row : ∀ a, x * P s a = x' * P' s' a) : Sure fun O => hit O X k s Y = hit O X' k s' Y := by
  let T := m + m' + 3
  let c : Fin T := ⟨0, by omega⟩
  obtain ⟨V, R, kV, a1, a2, a3, a4⟩ := placed t s (T := T) (by omega) c
  obtain ⟨V', R', kV', b1, b2, b3, b4⟩ := placed t' s' (T := T) (by omega) c
  have hR' : (x' • R')ᴴ * (x' • R') = (M : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, b4, ← h']
  obtain ⟨l, l0, turn⟩ := turn_elsewhere (x' • R') c M M0 hR'
  obtain ⟨K, e1, e2, e3, e4⟩ := turn R x (by rw [a4]; exact h) fun a => by rw [Matrix.smul_apply, a3, b3, smul_eq_mul]; exact row a
  obtain ⟨K', f1, f2, f3, f4⟩ := turn R' x' (by rw [b4]; exact h') fun a => by rw [Matrix.smul_apply, smul_eq_mul]
  have whole : ∀ {y : G}, y ≠ 0 → 0 < (norm2 y).toNat * (l * l) ∧ (((norm2 y).toNat * (l * l) : ℕ) : G) = star y * y * (l * l) := fun {y} y0 => by
    have p := norm2_pos y0
    refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos l0 l0), ?_⟩
    have : (((norm2 y).toNat : ℕ) : G) = ((norm2 y : ℤ) : G) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg p.le]
    rw [star_mul_sq]; push_cast; rw [this]
  obtain ⟨V1, g4, g2, g3⟩ := turned_there (whole x0).1 a1 a2 (by rw [(whole x0).2]; exact e1) e2 e3 e4
  obtain ⟨V1', i4, i2, i3⟩ := turned_there (whole x0').1 b1 b2 (by rw [(whole x0').2]; exact f1) f2 f3 f4
  let g : Fin T := ⟨1, by omega⟩
  let g' : Fin T := ⟨2, by omega⟩
  have inj := Fin.castAdd_injective T T
  have cg : c ≠ g := fun e => by simpa [c, g] using congrArg Fin.val e
  have cg' : c ≠ g' := fun e => by simpa [c, g'] using congrArg Fin.val e
  have gg : g ≠ g' := fun e => by simpa [g, g'] using congrArg Fin.val e
  have D := d.trans (kV.trans g4).done
  have D' := d'.trans (kV'.trans i4).done
  refine (((kV.trans g4).hit (d.ok o)).and (((kV'.trans i4).hit (d'.ok o)).and (hit_left (D.ok o) (D'.ok o) (D.names.trans D'.names.symm) (fun Z u => ?_) (fun Z => (D.pages Z).trans (D'.pages Z).symm)
    (s := Fin.castAdd T c) (g := Fin.castAdd T g) (g' := Fin.castAdd T g') (fun e => cg (inj e)) (fun e => cg' (inj e)) (fun e => gg (inj e)) (fun Z => ?_) fun Z => ?_))).mono fun O _ a => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · rw [g2, i2]
    · rw [g3, i3]
  · rw [g2]; simp [cg.symm, num_zero]
  · rw [g2]; simp [cg'.symm, num_zero]
  · rw [a.1, a.2.1, a.2.2]

/-- The strip `s` of `X` has the row `r`, normalized by `μ`. -/
def Shows (b : Course n) (μ : ℕ) (r : Fin n → G) (X : Course m) (s : Fin m) : Prop :=
  Done b X ∧ ∃ (P : Matrix (Fin m) (Fin n) G) (x y : G) (N : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ Tells b X P ∧ Pᴴ * P = (N : G) • (1 : Matrix (Fin n) (Fin n) G) ∧ norm2 y * N = norm2 x * (μ * μ) ∧
    ∀ a, y * P s a = x * r a

/-- **The relative frequency depends on the normalized row only.** -/
theorem same_row {m' : ℕ} (o : Ok b k Y) {μ : ℕ} (μ0 : 0 < μ) {r : Fin n → G} {X : Course m} {s : Fin m} {X' : Course m'} {s' : Fin m'} (h : Shows b μ r X s) (h' : Shows b μ r X' s') :
    Sure fun O => hit O X k s Y = hit O X' k s' Y := by
  obtain ⟨d, P, x, y, N, x0, y0, t, e, f, q⟩ := h
  obtain ⟨d', P', x', y', N', x0', y0', t', e', f', q'⟩ := h'
  have px := norm2_pos x0
  have px' := norm2_pos x0'
  have cM : ((((norm2 x).toNat * (norm2 x').toNat * (μ * μ) : ℕ) : ℤ)) = norm2 x * norm2 x' * (μ * μ) := by
    push_cast; rw [Int.toNat_of_nonneg px.le, Int.toNat_of_nonneg px'.le]
  refine same_row_exact o d d' t t' (x := y * x') (x' := y' * x) (M := (norm2 x).toNat * (norm2 x').toNat * (μ * μ)) (mul_ne_zero y0 x0') (mul_ne_zero y0' x0)
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos μ0 μ0)) ?_ ?_ fun a => ?_
  · rw [e, smul_smul, star_mul_sq, ← Int.cast_natCast (R := G) (_ * _ * _), cM, ← Int.cast_natCast (R := G) N, ← Int.cast_mul]; congr 2
    rw [norm2_mul]; linear_combination norm2 x' * f
  · rw [e', smul_smul, star_mul_sq, ← Int.cast_natCast (R := G) (_ * _ * _), cM, ← Int.cast_natCast (R := G) N', ← Int.cast_mul]; congr 2
    rw [norm2_mul]; linear_combination norm2 x * f'
  · linear_combination x' * q a - x * q' a
end

end Paper50.InMarks

open Paper50.InMarks in
#print axioms turn_elsewhere
open Paper50.InMarks in
#print axioms same_row
