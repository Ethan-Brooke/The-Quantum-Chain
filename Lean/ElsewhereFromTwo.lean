/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsDoneToOne

/-!
# The squares from two sentences about two systems

`WhatIsDoneElsewhere` assumes of one system that what is done among its other places leaves no trace at this one. Here this is derived from two sentences about two systems.

1. *Apart* (`Apart`): what is done to one of two, if nothing is lost, doesn't change how often the other is found at each of its places.
2. *Noted* (`Noted`): let another system take note of whether this one is at `c`. It goes to its second place if so, and stays at its first if not. Then it is found there as often as this one is found at `c` when nobody takes note.

*Results.*
* The two sentences give the condition on one system (`elsewhere_from_two`), and it takes nothing else. What is done among the places other than `c` never touches the note (`the_note_is_left`).
* With the other three conditions of `NoTrace` the squares follow, on four places or more (`the_squares_from_two`), and on two and three as well, if one that stands still beside it makes no difference (`few_places_too`).
* The squares satisfy both sentences (`the_squares_have_both`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two
open Simple (turn val)
variable {n : ℕ}

/-- **the note:** the second goes to its place 1 if the first is at `c`, and stays at 0 if it isn't -/
def noteOf (c i : Fin n) : Fin 2 := if i = c then 1 else 0
/-- the run with the note taken -/
def noting (c : Fin n) (x : Runs n) : Runs (n * 2) := fun s => if secondOf (a := n) (b := 2) s = noteOf c (firstOf (a := n) (b := 2) s) then x (firstOf (a := n) (b := 2) s) else []

/-- **what is done to one of two leaves no trace at the other** -/
def Apart {a b : ℕ} (t : Runs (a * b) → Fin (a * b) → ℝ) : Prop := ∀ F : List (Doing a), NothingLost F → ∀ y j, atSecond t (allOf (F.map (toFirst b)) y) j = atSecond t y j
/-- **taking note of whether it is at `c` doesn't change how often it's found there** -/
def Noted (s : Runs n → Fin n → ℝ) (t : Runs (n * 2) → Fin (n * 2) → ℝ) : Prop := ∀ c x, atSecond t (noting c x) 1 = s x c

/-- **what is done among the others never touches the note:** to take note first and then do it is to do it first and then take note -/
theorem the_note_is_left {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) (x : Runs n) : noting c (allOf F x) = allOf (F.map (toFirst 2)) (noting c x) := by
  funext s
  rw [← two_of (a := n) (b := 2) s, first_does]
  have same : ∀ P ∈ F, noteOf c (P.src (firstOf (a := n) (b := 2) s)) = noteOf c (firstOf (a := n) (b := 2) s) := fun P hP => by
    have : P.src (firstOf (a := n) (b := 2) s) = c ↔ firstOf (a := n) (b := 2) s = c :=
      ⟨fun e => P.src.injective (e.trans (hc P hP).symm), fun e => by rw [e, hc P hP]⟩
    simp [noteOf, this]
  simp only [noting, first_two, second_two, column, allOf]
  by_cases e : secondOf (a := n) (b := 2) s = noteOf c (firstOf (a := n) (b := 2) s)
  · rw [if_pos e]; exact List.flatMap_congr fun P hP => by rw [same P hP, if_pos e]
  · rw [if_neg e]; symm; rw [List.flatMap_eq_nil_iff]; intro P hP; rw [same P hP, if_neg e]; rfl

/-- **(T4) from two occupants.** What is done among the other places, if nothing is lost and `c` is left to itself, doesn't change how often it's found at `c` -/
theorem elsewhere_from_two {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : Apart t) (noted : Noted s t) (F : List (Doing n)) (c : Fin n) (lost : NothingLost F) (hc : LeftAlone F c) (x : Runs n) :
    s (allOf F x) c = s x c := by
  rw [← noted, the_note_is_left hc, apart F lost, noted]

/-- so the four rules hold, with the two sentences in place of (T4) -/
theorem no_trace_from_two {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : Apart t) (noted : Noted s t)
    (order : ∀ x y : Runs n, (∀ i, (x i).Perm (y i)) → s x = s y) (round : ∀ (x : Runs n) i, x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, x i = [] → s x i = 0) (one : ∀ (x : Runs n) i, comesTo (x i) ≠ 0 → ∑ o, s x o = 1) : NoTrace s :=
  ⟨order, round, nothing, one, elsewhere_from_two apart noted⟩
/-- **and the squares follow,** for four places or more -/
theorem the_squares_from_two {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : Apart t) (noted : Noted s t)
    (order : ∀ x y : Runs n, (∀ i, (x i).Perm (y i)) → s x = s y) (round : ∀ (x : Runs n) i, x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, x i = [] → s x i = 0) (one : ∀ (x : Runs n) i, comesTo (x i) ≠ 0 → ∑ o, s x o = 1)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  obtain ⟨i, hi⟩ := x0; exact (no_trace_from_two apart noted order round nothing one).the_squares four x hi c

/-- one stands still at `j₀`, beside the other -/
def beside {b : ℕ} (j₀ : Fin b) (x : Runs n) : Runs (n * b) := fun s => if secondOf (a := n) (b := b) s = j₀ then x (firstOf (a := n) (b := b) s) else []
/-- **for two places and three as well.** Let one with `b` places stand still beside it, so that the two together have four places or more. If that makes no difference to how often it's found at each place, and the two together are raw, then the squares follow -/
theorem few_places_too {b : ℕ} {s : Runs n → Fin n → ℝ} {t : Runs (n * b) → Fin (n * b) → ℝ} (h : NoTrace t) (four : 4 ≤ n * b) (j₀ : Fin b)
    (still : ∀ x c, ∑ j, t (beside j₀ x) (two c j) = s x c) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  have am : ∀ i j, amp (beside j₀ x) (two i j) = if j = j₀ then amp x i else 0 := fun i j => by
    by_cases e : j = j₀ <;> simp [amp, beside, e, comesTo]
  have b0 : NotAll (beside j₀ x) := by
    obtain ⟨i, hi⟩ := x0
    refine ⟨two i j₀, ?_⟩
    have := am i j₀; rw [if_pos rfl] at this; unfold amp at this; rwa [this]
  rw [← still, Finset.sum_congr rfl fun j _ => found_as_the_squares h four b0 _, ← Finset.sum_div, all_pairs]
  simp only [am]
  rw [Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp), Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  simp only [if_true]; rfl

/-- **the squares have both** -/
theorem the_squares_have_both : Apart (shares (n := n * 2)) ∧ Noted (shares (n := n)) (shares (n := n * 2)) := by
  have at2 : ∀ {a b : ℕ} (y : Runs (a * b)) (j : Fin b), atSecond shares y j = sizeAt y j / ∑ j, sizeAt y j := fun y j => by
    unfold atSecond shares; rw [← Finset.sum_div]; congr 1; exact in_all_sizes y
  constructor
  · intro F lost y j
    obtain ⟨N, N0, hN⟩ := lost
    rw [at2, at2]; simp only [size_done hN, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (by exact_mod_cast N0.ne')
  · intro c x
    have am : ∀ i j, amp (noting c x) (two i j) = if j = noteOf c i then amp x i else 0 := fun i j => by
      by_cases e : j = noteOf c i <;> simp [amp, noting, e, comesTo]
    have s1 : sizeAt (noting c x) 1 = normSq (amp x c) := by
      unfold sizeAt; simp only [am]
      rw [Finset.sum_eq_single c (fun i _ e => by simp [noteOf, e]) (by simp)]; simp [noteOf]
    have all : ∑ j, sizeAt (noting c x) j = ∑ i, normSq (amp x i) := by
      unfold sizeAt; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [am]; rw [Finset.sum_eq_single (noteOf c i) (fun j _ e => by simp [e]) (by simp)]; simp
    rw [at2, s1, all]; rfl

end Minimal.Stages.Own.Two
#print axioms Minimal.Stages.Own.Two.the_note_is_left
#print axioms Minimal.Stages.Own.Two.elsewhere_from_two
#print axioms Minimal.Stages.Own.Two.the_squares_from_two
#print axioms Minimal.Stages.Own.Two.few_places_too
#print axioms Minimal.Stages.Own.Two.the_squares_have_both
