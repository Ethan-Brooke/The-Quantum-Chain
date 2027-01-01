/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import ElsewhereFromTwo

/-!
# The two sentences need only be said where something is left

`ElsewhereFromTwo` has *Apart* and *Noted* for all runs, those too in which everything cancels. That says more than is meant, since of such a run nothing is known. Here both are said only of runs in which not everything cancels. Nothing that was had from them is lost: neither the condition on what is done elsewhere (`elsewhere_where_left`), nor the squares (`the_squares_where_left`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two
open Simple (turn val)
variable {n : ℕ}

/-- **what is done to one of two leaves no trace at the other,** unless everything cancels -/
def ApartW {a b : ℕ} (t : Runs (a * b) → Fin (a * b) → ℝ) : Prop := ∀ F : List (Doing a), NothingLost F → ∀ y, NotAll y → ∀ j, atSecond t (allOf (F.map (toFirst b)) y) j = atSecond t y j
/-- **taking note of whether it is at `c` doesn't change how often it's found there,** unless everything cancels -/
def NotedW (s : Runs n → Fin n → ℝ) (t : Runs (n * 2) → Fin (n * 2) → ℝ) : Prop := ∀ c x, NotAll x → atSecond t (noting c x) 1 = s x c

/-- something is left with the note as without -/
theorem noting_left {c : Fin n} {x : Runs n} (x0 : NotAll x) : NotAll (noting c x) := by
  obtain ⟨i, hi⟩ := x0
  exact ⟨two i (noteOf c i), by simpa [noting] using hi⟩
/-- what loses nothing leaves something only where there was something -/
theorem left_before {F : List (Doing n)} (hF : NothingLost F) {x : Runs n} (y0 : NotAll (allOf F x)) : NotAll x := by
  obtain ⟨N, -, hN⟩ := hF
  by_contra no
  have z : ∀ s, comesTo (x s) = 0 := fun s => by by_contra e; exact no ⟨s, e⟩
  have w := whole hN x
  simp only [z, map_zero, Finset.sum_const_zero, mul_zero] at w
  obtain ⟨s, hs⟩ := y0
  exact hs (normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => normSq_nonneg _).1 w s (Finset.mem_univ s)))

/-- **condition (T4) where something is left** -/
theorem elsewhere_where_left {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : ApartW t) (noted : NotedW s t) (F : List (Doing n)) (c : Fin n) (lost : NothingLost F) (hc : LeftAlone F c) {x : Runs n} (x0 : NotAll x) :
    s (allOf F x) c = s x c := by
  rw [← noted c _ (still_there lost x0), the_note_is_left hc, apart F lost _ (noting_left x0), noted c x x0]

/-- **the squares where something is left,** from the plain rules and the two sentences, each said only there -/
theorem the_squares_where_left {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : ApartW t) (noted : NotedW s t)
    (order : ∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → s x = s y) (round : ∀ (x : Runs n) i, NotAll x → x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) (one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  classical
  -- where everything cancels, take the squares, which say nought there
  let u : Runs n → Fin n → ℝ := fun x => if NotAll x then s x else shares x
  have sq := the_squares_keep_them (n := n)
  have same : ∀ x y : Runs n, (∀ i, comesTo (x i) = comesTo (y i)) → (NotAll x ↔ NotAll y) := fun x y e => by unfold NotAll; simp only [e]
  have rules : NoTrace u := by
    refine ⟨fun x y p => ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i hi => ?_, fun F c lost hc x => ?_⟩
    · have e := same x y fun i => ((p i).map val).sum_eq
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.1 k)]; exact order x y k p
      · simp only [u, if_neg k, if_neg fun h => k (e.2 h)]; exact sq.order x y p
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
      · simp only [u, if_pos k, if_pos (still_there lost k)]; exact elsewhere_where_left apart noted F c lost hc k
      · simp only [u, if_neg k, if_neg fun h => k (left_before lost h)]; exact sq.elsewhere F c lost hc x
  obtain ⟨i, hi⟩ := id x0
  have := rules.the_squares four x hi c
  simpa only [u, if_pos x0] using this

/-- said of all runs, they hold of these -/
theorem no_more_than_before {s : Runs n → Fin n → ℝ} {t : Runs (n * 2) → Fin (n * 2) → ℝ} (apart : Apart t) (noted : Noted s t) : ApartW t ∧ NotedW s t :=
  ⟨fun F lost y _ j => apart F lost y j, fun c x _ => noted c x⟩

end Minimal.Stages.Own.Two
#print axioms Minimal.Stages.Own.Two.elsewhere_where_left
#print axioms Minimal.Stages.Own.Two.the_squares_where_left
