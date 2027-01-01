/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# What the rule of pairs does

Sorkin's rule says that what three alternatives give together is had from them singly and two at a time. It is studied here for a number that is given to every list of things. The things can be the moments of a run, or anything else.

* The rule says that every case is one thing, or two (`pairs_are`, `pairs_only`).
* There is no fixed number of cases behind it (`no_fixed_number`): if no list has more than some number, then no list has any.
* What has cancelled need only give no answer (`cancelled_is_gone`). Then to put in two that cancel changes nothing anywhere.
-/
set_option autoImplicit false
namespace Minimal.Pairs
variable {α : Type}

/-- a number for every list: the order isn't told, three heaps come to what they come to two at a time, and nothing is found where nothing is -/
structure InTwos (f : List α → ℝ) : Prop where
  order : ∀ F G : List α, F.Perm G → f F = f G
  pairs : ∀ A B C : List α, f (A ++ B ++ C) + f A + f B + f C = f (A ++ B) + f (A ++ C) + f (B ++ C) + f []
  nothing : f [] = 0

/-- what two heaps come to together, over what each comes to alone -/
def both (f : List α → ℝ) (F G : List α) : ℝ := f (F ++ G) - f F - f G

namespace InTwos
variable {f : List α → ℝ} (h : InTwos f)
include h

theorem both_add (F G H : List α) : both f F (G ++ H) = both f F G + both f F H := by
  have := h.pairs F G H; have z := h.nothing; rw [List.append_assoc] at this; unfold both; linarith
theorem both_comm (F G : List α) : both f F G = both f G F := by
  unfold both; rw [h.order (F ++ G) (G ++ F) List.perm_append_comm]; ring
theorem both_nil (F : List α) : both f F [] = 0 := by unfold both; rw [h.nothing]; simp
theorem add_both (F G H : List α) : both f (F ++ G) H = both f F H + both f G H := by
  rw [h.both_comm, h.both_add, h.both_comm H, h.both_comm H]
end InTwos

/-- so much for each thing, and so much for each two of them -/
def told (w : α → ℝ) (b : α → α → ℝ) : List α → ℝ
  | [] => 0
  | m :: F => w m + (F.map (b m)).sum + told w b F

/-- **the rule of pairs says that every case is one thing, or two** -/
theorem pairs_are {f : List α → ℝ} (h : InTwos f) (F : List α) : f F = told (fun m => f [m]) (fun m k => both f [m] [k]) F := by
  have one : ∀ (m : α) (F : List α), both f [m] F = (F.map fun k => both f [m] [k]).sum := fun m F => by
    induction F with
    | nil => simp [h.both_nil]
    | cons k F ih => rw [show both f [m] (k :: F) = both f [m] [k] + both f [m] F from h.both_add [m] [k] F, ih]; simp
  induction F with
  | nil => exact h.nothing
  | cons m F ih =>
    have e : both f [m] F = f (m :: F) - f [m] - f F := rfl
    rw [told, ← ih, ← one]; linarith

/-- and the other way: whatever is so told keeps the rule -/
theorem pairs_only (w : α → ℝ) (b : α → α → ℝ) (s : ∀ m k, b m k = b k m) : InTwos (told w b) := by
  let x : List α → List α → ℝ := fun F G => (F.map fun m => (G.map (b m)).sum).sum
  have two : ∀ F G, told w b (F ++ G) = told w b F + told w b G + x F G := fun F G => by
    induction F with
    | nil => simp [told, x]
    | cons m F ih => simp only [List.cons_append, told, ih, x, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
  have xl : ∀ F G H, x (F ++ G) H = x F H + x G H := fun F G H => by simp [x]
  refine ⟨fun F G p => ?_, fun A B C => ?_, rfl⟩
  · induction p with
    | nil => rfl
    | cons m p ih => rw [told, told, ih, (p.map _).sum_eq]
    | swap m k F => simp only [told, List.map_cons, List.sum_cons, s m k]; ring
    | trans _ _ i j => exact i.trans j
  · rw [two, two, two A C, two B C, xl]; simp [told]; ring

/-- a list, over and over -/
def times (F : List α) : ℕ → List α
  | 0 => []
  | k + 1 => times F k ++ F

theorem times_is {f : List α → ℝ} (h : InTwos f) (F : List α) (k : ℕ) : f (times F k) = k * f F + k * (k - 1) / 2 * both f F F := by
  have b : ∀ k : ℕ, both f (times F k) F = k * both f F F := fun k => by
    induction k with
    | zero => rw [times, h.both_comm, h.both_nil]; simp
    | succ k ih => rw [times, h.add_both, ih]; push_cast; ring
  induction k with
  | zero => simp [times, h.nothing]
  | succ k ih =>
    have e : both f (times F k) F = f (times F (k + 1)) - f (times F k) - f F := rfl
    rw [b, ih] at e; push_cast; linarith

/-- **There is no fixed number of cases behind the rule of pairs.** If no answer comes less often than never, and no run has more than `N` of them, then no run has any -/
theorem no_fixed_number {f : List α → ℝ} (h : InTwos f) (least : ∀ F, 0 ≤ f F) (N : ℝ) (most : ∀ F, f F ≤ N) (F : List α) : f F = 0 := by
  have t := times_is h F
  by_contra ne
  have p : 0 < f F := lt_of_le_of_ne (least F) (Ne.symm ne)
  rcases le_or_gt 0 (both f F F) with d | d
  · obtain ⟨k, hk⟩ := exists_nat_gt (N / f F)
    have a := most (times F (k + 1)); rw [t] at a; push_cast at a
    have : N < k * f F := (div_lt_iff₀ p).mp hk
    have q : 0 ≤ ((k : ℝ) + 1) * (k + 1 - 1) / 2 * both f F F := by have : (0 : ℝ) ≤ k := k.cast_nonneg; rw [add_sub_cancel_right]; positivity
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt (2 * f F / -both f F F)
    have a := least (times F (k + 1)); rw [t] at a; push_cast at a; rw [add_sub_cancel_right] at a
    have g : 2 * f F < k * -both f F F := (div_lt_iff₀ (by linarith)).mp hk
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith

/-- **What has cancelled need only give no answer.** Say of two that cancel that they give none, and of two such twos that they give none together. Then to put in two that cancel changes nothing, in any list -/
theorem cancelled_is_gone {f : List α → ℝ} (h : InTwos f) (least : ∀ F, 0 ≤ f F) (opp : α → α)
    (one : ∀ k, f [k, opp k] = 0) (two : ∀ m k, f [m, opp m, k, opp k] = 0) (F : List α) (k : α) : f (F ++ [k, opp k]) = f F := by
  have self : both f [k, opp k] [k, opp k] = 0 := by
    have := two k k; have o := one k; simp only [both, List.cons_append, List.nil_append]; linarith
  have up : ∀ m, 0 ≤ both f [m] [k, opp k] := fun m => by
    by_contra c; push Not at c
    have r : ∀ j : ℕ, both f [m] (times [k, opp k] j) = j * both f [m] [k, opp k] := fun j => by
      induction j with
      | zero => rw [times, h.both_nil]; simp
      | succ j ih => rw [times, h.both_add, ih]; push_cast; ring
    obtain ⟨j, hj⟩ := exists_nat_gt (f [m] / -both f [m] [k, opp k])
    have g : f [m] < j * -both f [m] [k, opp k] := (div_lt_iff₀ (by linarith)).mp hj
    have e : both f [m] (times [k, opp k] j) = f ([m] ++ times [k, opp k] j) - f [m] - f (times [k, opp k] j) := rfl
    rw [r, times_is h, one, self] at e
    have := least ([m] ++ times [k, opp k] j); linarith
  have none : ∀ m, both f [m] [k, opp k] = 0 := fun m => by
    have a : both f [m, opp m] [k, opp k] = both f [m] [k, opp k] + both f [opp m] [k, opp k] := h.add_both [m] [opp m] [k, opp k]
    have b : both f [m, opp m] [k, opp k] = 0 := by simp only [both, List.cons_append, List.nil_append]; rw [two, one, one]; ring
    have := up m; have := up (opp m); linarith
  have all : both f F [k, opp k] = 0 := by
    induction F with
    | nil => rw [h.both_comm, h.both_nil]
    | cons m F ih => rw [show both f (m :: F) [k, opp k] = both f [m] [k, opp k] + both f F [k, opp k] from h.add_both [m] F _, none, ih, add_zero]
  have o := one k; unfold both at all; linarith

end Minimal.Pairs
#print axioms Minimal.Pairs.pairs_are
#print axioms Minimal.Pairs.pairs_only
#print axioms Minimal.Pairs.no_fixed_number
#print axioms Minimal.Pairs.cancelled_is_gone
