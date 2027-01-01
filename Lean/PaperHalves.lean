/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperLoss
import BornFromOneSymmetry

/-!
**The two halves of a pulse, for the article.**
A pulse carries a system from one strip to the other, and half of it divides the system equally. How many moments stay behind isn't settled by that.
1. If both halves are the same list of processes, at least half of the moments stay, whatever the list is. So the wrong share is at least `(1 - u) / 2` (`the_same_half_twice`).
2. That both halves come to the same isn't enough. `one` and `other` are free of loss and give the same amplitudes at every input (`they_come_to_the_same`, `both_lose_nothing`). After `one` and `one` the wrong share is `5 / 8 * (1 - u)`, after `one` and `other` it is `3 / 8 * (1 - u)` (`but_leave_unlike_numbers`).
3. Without any assumption on the halves, the share after the first half bounds what the numbers can hide (`by_the_middle`).
4. If what is done to one of two systems is noticed a little at the other, by at most `η`, the bound from a wrong share `E` is `2 * E + 153 * η` (`with_an_error`).
Last, a point on the symmetry of outcomes: there is a series with the symmetry that is periodic for each experiment (`each_with_a_period`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Halves
open Back (partly)
open Loss (across staying moments_two one_moment pulse stays_ahead)

/-- the two strips are left where they are, and every strip steps `n` times -/
def stay (n : ℕ) : Doing 2 := ⟨1, fun _ => n⟩
/-- the two strips are exchanged, and every strip steps `n` times -/
def cross (n : ℕ) : Doing 2 := ⟨Equiv.swap 0 1, fun _ => n⟩
def one : List (Doing 2) := [stay 0, stay 0, stay 2, cross 1]
def other : List (Doing 2) := [stay 0, cross 1, cross 1, cross 3]

theorem they_come_to_the_same (F : List (Doing 2)) (h : F = one ∨ F = other) (z : Fin 2 → ℂ) (s : Fin 2) : sums F z s = z s + I * z (Equiv.swap 0 1 s) := by
  rcases h with rfl | rfl <;> simp [sums, one, other, stay, cross, I_sq, I_pow_three]

theorem both_lose_nothing (F : List (Doing 2)) (h : F = one ∨ F = other) : NothingLost F := by
  apply nothing_lost (N := 2) (by decide)
  intro z
  funext s
  have back (a : Fin 2 → ℂ) : sums (F.map Doing.back) a s = a s - I * a (Equiv.swap 0 1 s) := by
    have h9 : I ^ 9 = I := by rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, I_pow_three, neg_pow]; simp [I_pow_three]; ring
    have h6 : I ^ 6 = -1 := by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, I_pow_three, neg_sq, I_sq]
    rcases h with rfl | rfl <;> simp [sums, one, other, stay, cross, Doing.back, one_back, Equiv.symm_swap, h9, h6, I_pow_three] <;> ring
  rw [back, they_come_to_the_same F h, they_come_to_the_same F h, Equiv.swap_apply_self]
  push_cast
  linear_combination (-z s) * I_mul_I

theorem nothing_is_left_there (F : List (Doing 2)) (h : F = one ∨ F = other) : shares (allOf F (allOf one one_moment)) 0 = 0 := by
  have e : ∀ i, comesTo (allOf one one_moment i) = comesTo (one_moment i) + I * comesTo (one_moment (Equiv.swap 0 1 i)) := fun i => by
    rw [comesTo_allOf, they_come_to_the_same one (.inl rfl)]
  have g : comesTo (allOf F (allOf one one_moment) 0) = 0 := by
    rw [comesTo_allOf, they_come_to_the_same F h, e, e, Equiv.swap_apply_self]
    simp [one_moment, comesTo, ← mul_assoc]
  unfold shares
  rw [g]
  simp

/-- **Two halves that come to the same leave unlike numbers of moments** -/
theorem but_leave_unlike_numbers (u : ℝ) : partly u (allOf one (allOf one one_moment)) 0 = 5 / 8 * (1 - u) ∧ partly u (allOf other (allOf one one_moment)) 0 = 3 / 8 * (1 - u) := by
  have t : (allOf one (allOf one one_moment) 0).length = 10 ∧ (allOf one (allOf one one_moment) 1).length = 6 ∧ (allOf other (allOf one one_moment) 0).length = 6 ∧ (allOf other (allOf one one_moment) 1).length = 10 := by decide
  unfold partly
  rw [nothing_is_left_there one (.inl rfl), nothing_is_left_there other (.inr rfl)]
  unfold balls
  simp only [Fin.sum_univ_two, t.1, t.2.1, t.2.2.1, t.2.2.2]
  push_cast
  constructor <;> ring

theorem the_same_pair (F : List (Doing 2)) (h : F = one ∨ F = other) : (∀ z s, sums F z s = z s + I * z (Equiv.swap 0 1 s)) ∧ NothingLost F := ⟨they_come_to_the_same F h, both_lose_nothing F h⟩

/-- if at least as many moments stay as cross, the share is at least the half that the numbers give -/
theorem at_least_half (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1) (x : Runs 2) (hx : (x 1).length ≤ (x 0).length) (left : x 0 ≠ []) : (1 - u) / 2 ≤ partly u x 0 := by
  have p : (0 : ℝ) < (x 0).length := Nat.cast_pos.2 (List.length_pos_iff.2 left)
  have le' : ((x 1).length : ℝ) ≤ (x 0).length := Nat.cast_le.2 hx
  have q : (0 : ℝ) ≤ (x 1).length := Nat.cast_nonneg _
  have half : 1 / 2 ≤ balls x 0 := by
    unfold balls
    rw [Fin.sum_univ_two]
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have pos : 0 ≤ shares x 0 := div_nonneg (normSq_nonneg _) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  unfold partly
  linarith [mul_le_mul_of_nonneg_left half (sub_nonneg.mpr u1), mul_nonneg u0 pos]

theorem two_lists (F G : List (Doing 2)) (x : Runs 2) : ((allOf G (allOf F x) 0).length : ℤ) - (allOf G (allOf F x) 1).length = ((staying G : ℤ) - across G) * ((staying F : ℤ) - across F) * ((x 0).length - ((x 1).length : ℤ)) := by
  rw [(moments_two G _).1, (moments_two G _).2, (moments_two F _).1, (moments_two F _).2]
  push_cast
  ring

/-- **The same list twice leaves at least half of the moments**, whatever the list is -/
theorem the_same_half_twice (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1) (F : List (Doing 2)) (x : Runs 2) (hx : (x 1).length ≤ (x 0).length) (left : allOf F (allOf F x) 0 ≠ []) : (1 - u) / 2 ≤ partly u (allOf F (allOf F x)) 0 := by
  refine at_least_half u u0 u1 _ ?_ left
  have v := two_lists F F x
  have c : (0 : ℤ) ≤ (x 0).length - ((x 1).length : ℤ) := by omega
  have q := mul_nonneg (mul_self_nonneg ((staying F : ℤ) - across F)) c
  omega

/-- **The share in the middle.** `D` and `G` are the differences of the numbers of processes that stay and cross, over their sum, for the first half and the second. `Q` is the share after the first half, and `E` at least the share at the end -/
theorem by_the_middle (u D G Q E : ℝ) (hG : |G| ≤ 1) (hq : Q - 1 / 2 = (1 - u) * D / 2) (he : (1 - u) * (1 + D * G) / 2 ≤ E) : 1 - u ≤ 2 * E + 2 * |Q - 1 / 2| := by
  have h := neg_abs_le ((Q - 1 / 2) * G)
  rw [abs_mul] at h
  have h' := mul_le_mul_of_nonneg_left hG (abs_nonneg (Q - 1 / 2))
  have w : -|Q - 1 / 2| ≤ (Q - 1 / 2) * G := by linarith
  rw [hq] at w ⊢
  linarith

/-- the bound for every run, if the wrong share `E` was measured and not `p` -/
theorem with_an_error (η p E L : ℝ) (least : (1 - (2 * p - 1)) / 2 ≤ L) (hE : L ≤ E + 51 * η) : 2 * (1 - p) + 51 * η ≤ 2 * E + 153 * η := by
  linarith

end Minimal.Stages.Own.Two.Halves

namespace Minimal.OneSymmetry
variable {m : ℕ → ℕ} {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

/-- **There is a series with the symmetry that is periodic for each experiment.** The periods may differ from one experiment to another -/
theorem each_with_a_period : ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι, EquallyOften σ comes ∧ ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), ∃ k : ℕ, 0 < k ∧ Function.Periodic (comes a) k := by
  obtain ⟨w, -⟩ := there_is_a_fair_one (σ := σ)
  refine ⟨w.goesRound.comes, w.goesRound.asOften, ?_⟩
  intro n T a
  refine ⟨Fintype.card (w.Λ a), Fintype.card_pos, ?_⟩
  intro j
  change w.out a (overAndOver (w.Λ a) (j + Fintype.card (w.Λ a))) = w.out a (overAndOver (w.Λ a) j)
  simp [overAndOver]
end Minimal.OneSymmetry

/-! Names for statements of the article, 365 to 370. -/
namespace Paper
alias theorem365 := Minimal.Stages.Own.Two.Halves.the_same_half_twice
alias theorem366 := Minimal.Stages.Own.Two.Halves.the_same_pair
alias theorem367 := Minimal.Stages.Own.Two.Halves.but_leave_unlike_numbers
alias theorem368 := Minimal.Stages.Own.Two.Halves.by_the_middle
alias theorem369 := Minimal.Stages.Own.Two.Halves.with_an_error
alias theorem370 := Minimal.OneSymmetry.each_with_a_period
end Paper
#print axioms Paper.theorem365
#print axioms Paper.theorem366
#print axioms Paper.theorem367
#print axioms Paper.theorem368
#print axioms Paper.theorem369
#print axioms Paper.theorem370
