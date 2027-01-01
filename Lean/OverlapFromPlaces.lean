/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsDoneToOne
import PaperAsked
import MinimalSquare

/-!
**The overlap of two superpositions, from how often a system is found at its strips.**

Two lists `Q` and `P` of configurations of `n` strips are laid over each other in one system of `2n + 2` strips, beside one strip with a known moment.
1. There is a run without a record that does it, and that brings every configuration back (`laid_over`).
2. How often the system is found at the first `n` strips, less how often at the next `n`, over four times how often at the known strip, is the overlap of the two lists: the sum of the overlaps of all pairs of their members (`overlap_from_places`). With `Q` stepped once it is the imaginary part (`and_the_imaginary_part`).
It uses the squares, and doesn't give them.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Overlap
open Simple (Bits val turn z zs)
variable {n m : ℕ}

/-- the strips: `n` for the sum, `n` for the difference, the known one, and one that stays empty -/
abbrev Places (n : ℕ) : Type := (Fin n ⊕ Fin n) ⊕ Fin 2
/-- what the strips are to come to, but for a common factor -/
noncomputable def laid (u v : Fin n → ℂ) : Places n → ℂ
  | .inl (.inl a) => u a + v a
  | .inl (.inr a) => u a - v a
  | .inr k => if k = 0 then 1 + I else 0

theorem sum_places (f : Places n → ℝ) : ∑ s, f s = (∑ a, f (.inl (.inl a))) + (∑ a, f (.inl (.inr a))) + (f (.inr 0) + f (.inr 1)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
theorem difference (u v : Fin n → ℂ) : (∑ a, normSq (u a + v a)) - ∑ a, normSq (u a - v a) = 4 * (star u ⬝ᵥ v).re := by
  rw [dotProduct, re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [normSq_apply]; ring

/-- from the shares of any such state -/
theorem from_shares {q : Runs m → Fin m → ℝ} (h : NoTrace q) (four : 4 ≤ m) (e : Places n ≃ Fin m) (u v : Fin n → ℂ) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid u v s) :
    0 < q x (e (.inr 0)) ∧ ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = (star u ⬝ᵥ v).re / 2 := by
  have cc := normSq_pos.2 c0
  have k0 : normSq (comesTo (x (e (.inr 0)))) = normSq c * 2 := by rw [hx, normSq_mul]; congr 1; norm_num [laid, normSq_apply]
  have x0 : comesTo (x (e (.inr 0))) ≠ 0 := by rw [← normSq_pos, k0]; positivity
  set D := ∑ s, normSq (comesTo (x s)) with hD
  have pos : 0 < D := Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨_, Finset.mem_univ _, normSq_pos.2 x0⟩
  have sq : ∀ s, q x (e s) = normSq c * normSq (laid u v s) / D := fun s => by rw [h.the_squares four x x0]; unfold shares; rw [hx, normSq_mul]
  have r : q x (e (.inr 0)) = normSq c * 2 / D := by rw [sq]; congr 2; norm_num [laid, normSq_apply]
  refine ⟨by rw [r]; positivity, ?_⟩
  have d : (∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a))) = normSq c * (4 * (star u ⬝ᵥ v).re) / D := by
    simp only [sq, laid]
    rw [← difference, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [d, r]; field_simp

/-- **The overlap of two lists, from places.** It is the sum of the overlaps of all pairs of members, so the number of records in all their comparisons, less its mean -/
theorem overlap_from_places {q : Runs m → Fin m → ℝ} (h : NoTrace q) (four : 4 ≤ m) (e : Places n ≃ Fin m) (Q P : List (Bits n)) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid (zs Q) (zs P) s) :
    0 < q x (e (.inr 0)) ∧ ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = Minimal.cross2 Q P := by
  rw [Minimal.cross_is]; exact from_shares h four e _ _ c0 hx
/-- **and with the first list stepped once, the imaginary part** of half the inner product -/
theorem and_the_imaginary_part {q : Runs m → Fin m → ℝ} (h : NoTrace q) (four : 4 ≤ m) (e : Places n ≃ Fin m) (Q P : List (Bits n)) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid (I • zs Q) (zs P) s) :
    ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = (star (zs Q) ⬝ᵥ zs P).im / 2 := by
  rw [(from_shares h four e _ _ c0 hx).2]
  congr 1
  rw [star_smul, smul_dotProduct]; simp

/-! ## The run -/

/-- a state is `1 + i` times a power of `i` -/
def quarter (p : Bool × Bool) : GaussianInt := if p.1 then (if p.2 then 1 else ⟨0, -1⟩) else (if p.2 then ⟨0, 1⟩ else -1)
theorem quarter_is (p : Bool × Bool) : GaussianInt.toComplex (quarter p) * (1 + I) = val p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [quarter, val, GaussianInt.toComplex_def] <;> ring_nf <;> simp [I_sq] <;> ring
def quarters (H : List (Bits n)) (a : Fin n) : GaussianInt := (H.map fun x => quarter (x a)).sum
theorem quarters_are (H : List (Bits n)) (a : Fin n) : GaussianInt.toComplex (quarters H a) * (1 + I) = zs H a := by
  induction H with
  | nil => simp [quarters, zs]
  | cons x H ih =>
    rw [Simple.zs_cons, Pi.add_apply, ← ih, show z x a = val (x a) from rfl, ← quarter_is]
    simp [quarters, add_mul]
/-- the same for the whole system -/
def rows (Q P : List (Bits n)) : Places n → GaussianInt
  | .inl (.inl a) => quarters Q a + quarters P a
  | .inl (.inr a) => quarters Q a - quarters P a
  | .inr k => if k = 0 then 1 else 0
theorem rows_are (Q P : List (Bits n)) (s : Places n) : GaussianInt.toComplex (rows Q P s) * (1 + I) = laid (zs Q) (zs P) s := by
  rcases s with (a | a) | k
  · simp [rows, laid, add_mul, quarters_are]
  · simp [rows, laid, sub_mul, quarters_are]
  · by_cases hk : k = 0 <;> simp [rows, laid, hk]

/-- **There is such a run.** Where each two strips can be exchanged, one closed run without a record, begun with every strip at `11`, comes to the two lists laid over each other -/
theorem laid_over [Movers] (e : Places n ≃ Fin m) (two : 2 ≤ m) (ex : ∀ a b : Fin m, a ≠ b → ∃ c, Movers.mv m c = Equiv.swap a b) (Q P : List (Bits n)) :
    ∃ w : Run m, mat1 w = 1 ∧ ∀ s, own w (vec fun _ => (true, true)) (e s) = (2 + 2 * I : ℂ) * laid (zs Q) (zs P) s := by
  let G : Matrix (Fin m) (Fin m) GaussianInt := of fun a b => if b = e (.inr 0) then rows Q P (e.symm a) else 0
  obtain ⟨w, hw, ho⟩ := (superposition (n := m)).1 two ex |>.1 G
  refine ⟨w, hw, fun s => ?_⟩
  rw [ho, Pi.smul_apply, smul_eq_mul]; congr 1
  rw [← rows_are, mulVec, dotProduct, Finset.sum_eq_single (e (.inr 0))]
  · simp [cx, G, vec, val]
  · intro b _ hb; simp [cx, G, hb]
  · simp

end Minimal.Stages.Own.Overlap
#print axioms Minimal.Stages.Own.Overlap.from_shares
#print axioms Minimal.Stages.Own.Overlap.overlap_from_places
#print axioms Minimal.Stages.Own.Overlap.and_the_imaginary_part
#print axioms Minimal.Stages.Own.Overlap.laid_over
