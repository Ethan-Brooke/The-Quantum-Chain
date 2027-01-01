/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperPoints

/-!
**The pairs without putting them in, for the question which strip it is.**
Put in: only what a strip's own moments come to matters for the sum (two that cancel leave nothing), what happens at another strip never makes an answer come more often, steps and exchanges leave alone how often any answer comes at all, and **one even division of two strips changes that by one and the same factor, whatever the state**. Nothing is said of three.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)

/-! ## 1. Whole numbers -/

/-- along a line -/
theorem along_a_line (h : ℤ → ℝ) (c : ℝ) (e : ∀ n, h (n + 1) + h (n - 1) = 2 * h n + 2 * c) (n : ℤ) : h n = h 0 + n * (h 1 - h 0 - c) + n ^ 2 * c := by
  have up : ∀ k : ℕ, h k = h 0 + k * (h 1 - h 0 - c) + k ^ 2 * c ∧ h (k + 1) = h 0 + (k + 1) * (h 1 - h 0 - c) + (k + 1) ^ 2 * c := by
    intro k; induction k with
    | zero => refine ⟨by simp, by simp; ring⟩
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := e (k + 1); push_cast at this ⊢
      rw [show (k : ℤ) + 1 - 1 = k by ring, ih.1, ih.2] at this; linear_combination this
  have down : ∀ k : ℕ, h (-k) = h 0 - k * (h 1 - h 0 - c) + k ^ 2 * c ∧ h (-k - 1) = h 0 - (k + 1) * (h 1 - h 0 - c) + (k + 1) ^ 2 * c := by
    intro k; induction k with
    | zero => refine ⟨by simp, ?_⟩; have := e 0; norm_num at this ⊢; linarith
    | succ k ih =>
      refine ⟨by push_cast; rw [show -((k : ℤ) + 1) = -k - 1 by ring]; exact ih.2, ?_⟩
      have := e (-k - 1); push_cast at this ⊢
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih.1, ih.2] at this
      rw [show -((k : ℤ) + 1) - 1 = -k - 1 - 1 by ring]; linear_combination this
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact_mod_cast (up k).1
  · have := (down k).1; push_cast; rw [this]; ring

/-- **the square, from sums and differences of two.** What goes by a quarter turn alike, and for which the sum and the difference of two come together to twice what the two come to, is the square, but for a factor. Nowhere is it asked that it be nought or more -/
theorem the_square (f : ℤ → ℤ → ℝ) (two : ∀ x y u v, f (x + u) (y + v) + f (x - u) (y - v) = 2 * f x y + 2 * f u v) (tn : ∀ x y, f (-y) x = f x y) (x y : ℤ) : f x y = (x ^ 2 + y ^ 2) * f 1 0 := by
  have z : f 0 0 = 0 := by have := two 0 0 0 0; simp at this; linarith
  have a := along_a_line (fun n => f x n) (f 0 1) (fun n => by simpa using two x n 0 1) y
  have b := along_a_line (fun n => f n 1) (f 1 0) (fun n => by simpa using two n 1 1 0) x
  have c := along_a_line (fun n => f n 0) (f 1 0) (fun n => by simpa using two n 0 1 0) x
  have t : f 0 1 = f 1 0 := by simpa using tn 1 0
  have k : f 1 1 = 2 * f 1 0 := by
    have p := two 0 1 1 0; have q := tn 1 1; simp at p; rw [q, t] at p; linarith
  beta_reduce at a b c
  rw [a, b, c, z, t, k]; ring

/-! ## 2. Moments -/
variable {n : ℕ}

/-- what a strip comes to is `1 + i` times a whole number, `x + i y`, and every such number can be had from moments of that strip alone -/
theorem can_be_had_alone (a : Fin n) (x y : ℤ) : ∃ F : List (Place n), comes F = Pi.single a ((1 + I) * (x + y * I)) := by
  have rep : ∀ (p : Bool × Bool) (k : ℕ), comes (List.replicate k ((a, p) : Place n)) = Pi.single a (k * val p) := fun p k => by
    induction k with
    | zero => simp [comes_nil]
    | succ k ih => rw [List.replicate_succ, comes_cons, ih, ← Pi.single_add]; congr 1; push_cast; ring
  have any : ∀ (p : Bool × Bool) (z : ℤ), ∃ F : List (Place n), comes F = Pi.single a (z * val p) := fun p z => by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact ⟨_, by simpa using rep p k⟩
    · refine ⟨_, (rep (turn (turn p)) k).trans ?_⟩
      congr 1; rw [Simple.val_turn, Simple.val_turn]; push_cast; linear_combination (k * val p : ℂ) * I_mul_I
  obtain ⟨F, hF⟩ := any (true, true) x
  obtain ⟨G, hG⟩ := any (turn (true, true)) y
  refine ⟨F ++ G, ?_⟩
  rw [comes_two, hF, hG, ← Pi.single_add]; congr 1
  rw [Simple.val_turn]; simp [val]; ring

theorem always_so (F : List (Place n)) (a : Fin n) : ∃ x y : ℤ, comes F a = (1 + I) * (x + y * I) := by
  induction F with
  | nil => exact ⟨0, 0, by simp [comes_nil]⟩
  | cons m F ih =>
    obtain ⟨x, y, h⟩ := ih
    rw [comes_cons, Pi.add_apply, h, Pi.single_apply]
    obtain ⟨b, p, q⟩ := m
    by_cases e : a = b
    · rw [if_pos e]
      cases p <;> cases q
      · exact ⟨x - 1, y, by simp [val]; ring⟩
      · exact ⟨x, y + 1, by simp [val]; linear_combination (-1 : ℂ) * I_mul_I⟩
      · exact ⟨x, y - 1, by simp [val]; linear_combination I_mul_I⟩
      · exact ⟨x + 1, y, by simp [val]; ring⟩
    · exact ⟨x, y, by rw [if_neg e, zero_add]⟩

/-! ## 3. Which strip -/

/-- **what happens elsewhere doesn't matter at all,** if it never makes the answer come more often, and two that cancel leave nothing -/
theorem elsewhere_is_nothing {ν : List (Place n) → ℝ} (num : ∀ F G, comes F = comes G → ν F = ν G) (o : Fin n) (gain : ∀ (F : List (Place n)) m, m.1 ≠ o → ν (F ++ [m]) ≤ ν F) (F G : List (Place n)) (h : comes F o = comes G o) : ν F = ν G := by
  have drop : ∀ (F : List (Place n)) m, m.1 ≠ o → ν (F ++ [m]) = ν F := fun F m hm => by
    refine le_antisymm (gain F m hm) ?_
    have g := gain (F ++ [m]) (m.1, turn (turn m.2)) hm
    rwa [num (F ++ [m] ++ [(m.1, turn (turn m.2))]) F (by
      have := two_cancel m; rw [List.append_assoc, comes_two]; rw [show [m] ++ [(m.1, turn (turn m.2))] = two m from rfl, this, add_zero])] at g
  have all : ∀ H F : List (Place n), ν (F ++ H) = ν (F ++ H.filter fun m => m.1 = o) := by
    intro H; induction H with
    | nil => exact fun F => rfl
    | cons m H ih =>
      intro F
      rw [show F ++ m :: H = (F ++ [m]) ++ H by simp, ih]
      by_cases e : m.1 = o
      · simp [e]
      · rw [List.filter_cons, if_neg (by simpa using e)]
        rw [num (F ++ [m] ++ _) ((F ++ H.filter fun m => m.1 = o) ++ [m]) (by simp only [comes_two]; abel)]
        exact drop _ m e
  have one : ∀ F : List (Place n), comes (F.filter fun m => m.1 = o) = Pi.single o (comes F o) := fun F => by
    funext s
    have := comes_inGroup (fun s : Fin n => s) o F s
    rw [Pi.single_apply]; rw [show (F.filter fun m => m.1 = o) = inGroup (fun s : Fin n => s) o F from rfl, this]
    split_ifs with e
    · rw [e]
    · rfl
  have F' := all F []; have G' := all G []; simp only [List.nil_append] at F' G'
  rw [F', G']; exact num _ _ (by rw [one, one, h])

/-- **Which strip it is, and the pairs come of themselves.** `a` and `b` are two strips. Put them through one even division: the first then comes to the sum of what the two came to, and the second to the difference. Say that this changes how often any answer comes at all by one factor, `k`, for every state of the two. Then each strip is named as often as its square says, for every run and every number of strips -/
theorem which_strip (ν : Fin n → List (Place n) → ℝ) (num : ∀ o F G, comes F = comes G → ν o F = ν o G) (none : ∀ o, ν o [] = 0) (gain : ∀ o (F : List (Place n)) m, m.1 ≠ o → ν o (F ++ [m]) ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F)
    (a b : Fin n) (ab : a ≠ b) (k : ℝ) (divided : ∀ F G : List (Place n), (∀ s, s ≠ a → s ≠ b → comes F s = 0) → comes G = Pi.single a (comes F a + comes F b) + Pi.single b (comes F a - comes F b) → ∑ o, ν o G = k * ∑ o, ν o F) :
    ∃ c : ℝ, ∀ o F, ν o F = c * normSq (comes F o) := by
  choose L hL using fun (s : Fin n) (x y : ℤ) => can_be_had_alone s x y
  let f : ℤ → ℤ → ℝ := fun x y => ν a (L a x y)
  have own := fun o => elsewhere_is_nothing (num o) o (gain o)
  -- a list at one strip is named there or not at all
  have alone : ∀ s x y, ∑ o, ν o (L s x y) = ν s (L s x y) := fun s x y => Finset.sum_eq_single s (fun o _ ne => by
    rw [own o (L s x y) [] (by rw [hL, comes_nil]; simp [ne]), none]) fun h => absurd (Finset.mem_univ s) h
  -- every strip goes alike
  have like : ∀ s x y, ν s (L s x y) = f x y := fun s x y => by
    have e := exchanged s a (L s x y)
    rw [alone] at e; rw [← e]
    have c : comes (swapped s a (L s x y)) = comes (L a x y) := by
      funext t; rw [comes_swapped, hL, hL, Pi.single_apply, Pi.single_apply]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have := congrArg (Equiv.swap s a) h; simpa using this
      · rw [h]; simp
    rw [Finset.sum_congr rfl fun o _ => num o _ _ c, alone]
  have of : ∀ (o : Fin n) (F : List (Place n)) (x y : ℤ), comes F o = (1 + I) * (x + y * I) → ν o F = f x y := fun o F x y h => by
    rw [← like o x y]; exact own o _ _ (by rw [h, hL, Pi.single_eq_same])
  have f0 : f 0 0 = 0 := by rw [← of a [] 0 0 (by simp [comes_nil]), none]
  -- one division
  have tot : ∀ x y u v, ∑ o, ν o (L a x y ++ L b u v) = f x y + f u v := fun x y u v => by
    rw [Finset.sum_eq_add a b ab (fun o _ ne => ?_) (fun h => absurd (Finset.mem_univ a) h) (fun h => absurd (Finset.mem_univ b) h), of a _ x y (by simp [comes_two, hL, ab]), of b _ u v (by simp [comes_two, hL, ab.symm])]
    rw [of o _ 0 0 (by simp [comes_two, hL, ne.1, ne.2]), f0]
  have div : ∀ x y u v, f (x + u) (y + v) + f (x - u) (y - v) = k * (f x y + f u v) := fun x y u v => by
    rw [← tot, ← tot x y u v]
    refine divided _ _ (fun s sa sb => by simp [comes_two, hL, sa, sb]) ?_
    rw [comes_two, hL, hL]; congr 1 <;> congr 1 <;> simp [comes_two, hL, ab, ab.symm] <;> ring
  have k2 : ∀ x y, 2 * f x y = k * f x y := fun x y => by have := div x y 0 0; simp [f0] at this; linarith
  have two : ∀ x y u v, f (x + u) (y + v) + f (x - u) (y - v) = 2 * f x y + 2 * f u v := fun x y u v => by rw [div, k2, k2]; ring
  have tn : ∀ x y, f (-y) x = f x y := fun x y => by
    have e := stepped a (L a x y); rw [alone] at e
    refine Eq.trans ?_ e
    have c : comes (oneOn a (L a x y)) = comes (L a (-y) x) := by
      funext t; rw [comes_oneOn, hL, hL]
      by_cases h : t = a
      · subst h; simp; linear_combination ((1 + I) * y : ℂ) * I_mul_I
      · simp [h]
    rw [Finset.sum_congr rfl fun o _ => num o _ _ c, alone]
  refine ⟨f 1 0 / 2, fun o F => ?_⟩
  obtain ⟨x, y, h⟩ := always_so F o
  rw [of o F x y h, the_square f two tn, h, normSq_mul]
  have e1 : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
  have e2 : normSq ((x : ℂ) + y * I) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by simp [normSq_apply]; ring
  rw [e1, e2]; ring

/-- **so the pairs hold,** and nothing was said of three -/
theorem and_the_pairs_hold (ν : List (Place n) → ℝ) (c : ℝ) (o : Fin n) (h : ∀ F, ν F = c * normSq (comes F o)) : InPairs ν := fun A B C => by
  have := squares_pairs o A B C; beta_reduce at this; simp only [h]; linear_combination c * this

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.the_square
#print axioms Minimal.Stages.Own.elsewhere_is_nothing
#print axioms Minimal.Stages.Own.which_strip
#print axioms Minimal.Stages.Own.and_the_pairs_hold
