/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import UnlessAllCancels
import NothingLostPlainly

/-!
**What is done among the other strips leaves no trace at this one: from two systems, with "nothing is lost" judged by the signals.**

`UnlessAllCancels` has this with "nothing is lost" judged by the amplitude. Here a list of processes is free of loss if every strip gets back the signals of `N` copies of its own moments, up to their order and up to whole cycles, as in the definition of the article. Both statements about two systems are made only of runs whose amplitude does not vanish.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Plainly
open Simple (turn val)
open Minimal.Stages.Own.Plain
variable {n : ℕ}

/-- **(M2)** what is done without loss to the first of two systems doesn't change how often the second is found at each of its strips -/
def ApartS {a b : ℕ} (t : Runs (a * b) → Fin (a * b) → ℝ) : Prop :=
  ∀ F : List (Doing a), ComesBack Plain.Alike F → ∀ y, NotAll y → ∀ j, atSecond t (allOf (F.map (toFirst b)) y) j = atSecond t y j

/-- **condition (T4), where something is left,** from (M1) and (M2) -/
theorem elsewhere_plainly {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : ApartS t) (noted : NotedW s t) (F : List (Doing n)) (c : Fin n) (lost : ComesBack Plain.Alike F) (hc : LeftAlone F c) {x : Runs n} (x0 : NotAll x) :
    s (allOf F x) c = s x c := by
  rw [← noted c _ (still_there (by_the_sums lost) x0), the_note_is_left hc, apart F lost _ (noting_left x0), noted c x x0]

/-- **the weights,** from the plain conditions and the two statements, each made only where something is left -/
theorem the_squares_plainly {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : ApartS t) (noted : NotedW s t)
    (told : ∀ x y : Runs n, NotAll x → (∀ i, Plain.Alike (x i) (y i)) → s x = s y) (round : ∀ (x : Runs n) i, NotAll x → x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) (one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  classical
  let u : Runs n → Fin n → ℝ := fun x => if NotAll x then s x else shares x
  have sq := the_squares_are_raw (n := n)
  have same : ∀ x y : Runs n, (∀ i, comesTo (x i) = comesTo (y i)) → (NotAll x ↔ NotAll y) := fun x y e => by unfold NotAll; simp only [e]
  have rules : Raw Plain.Alike u := by
    refine ⟨fun x y p => ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i hi => ?_, fun F c lost hc x => ?_⟩
    · have e := same x y fun i => alike_sum (p i)
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.1 k)]; exact told x y k p
      · simp only [u, if_neg k, if_neg fun h => k (e.2 h)]; exact sq.told x y p
    · have e := same (Function.update x i (x i ++ cycle)) x fun j => by
        by_cases ji : j = i
        · subst ji; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
        · rw [Function.update_of_ne ji]
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.2 k)]; exact round x i k hi
      · simp only [u, if_neg k, if_neg fun h => k (e.1 h)]; exact sq.round x i hi
    · by_cases k : NotAll x
      · simp only [u, if_pos k]; exact nothing x i k hi
      · simp only [u, if_neg k]; exact sq.nothing x i hi
    · have k : NotAll x := ⟨i, hi⟩
      simp only [u, if_pos k]; exact one x k
    · by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (still_there (by_the_sums lost) k)]; exact elsewhere_plainly apart noted F c lost hc k
      · simp only [u, if_neg k, if_neg fun h => k (left_before (by_the_sums lost) h)]; exact sq.elsewhere F c lost hc x
  obtain ⟨i, hi⟩ := id x0
  have := rules.the_squares four x hi c
  simpa only [u, if_pos x0] using this

/-- **and the squared amplitudes satisfy both** -/
theorem the_squares_have_them : ApartS (shares (n := n * 2)) ∧ NotedW (shares (n := n)) (shares (n := n * 2)) :=
  ⟨fun F lost y _ j => the_squares_have_both.1 F (by_the_sums lost) y j, fun c x _ => the_squares_have_both.2 c x⟩

/-- **any rule by the amplitudes satisfies (M1),** so that (M1) alone gives nothing: it is (M2) that fourth powers violate -/
theorem any_rule_is_noted (f : ℂ → ℝ) (f0 : f 0 = 0) (c : Fin n) (x : Runs n) : atSecond (byRule f) (noting c x) 1 = byRule f x c := by
  have am : ∀ (i : Fin n) (j : Fin 2), comesTo (noting c x (two i j)) = if j = noteOf c i then comesTo (x i) else 0 := fun i j => by
    by_cases e : j = noteOf c i <;> simp [noting, e, comesTo]
  have all : ∑ s, f (comesTo (noting c x s)) = ∑ i, f (comesTo (x i)) := by
    rw [all_pairs (a := n) (b := 2), Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [am]; rw [Finset.sum_eq_single (noteOf c i) (fun j _ e => by simp [e, f0]) (by simp)]; simp
  unfold atSecond byRule
  rw [← Finset.sum_div, all]; congr 1
  simp only [am]; rw [Finset.sum_eq_single c (fun i _ e => by simp [noteOf, e, f0]) (by simp)]; simp [noteOf]

end Minimal.Stages.Own.Two.Plainly
#print axioms Minimal.Stages.Own.Two.Plainly.elsewhere_plainly
#print axioms Minimal.Stages.Own.Two.Plainly.the_squares_plainly
#print axioms Minimal.Stages.Own.Two.Plainly.the_squares_have_them
#print axioms Minimal.Stages.Own.Two.Plainly.any_rule_is_noted
