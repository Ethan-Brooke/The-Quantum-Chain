/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatAYesLeaves

/-!
**For what a "yes" leaves, one demand is enough.**

`WhatAYesLeaves` asks two things of a first record: that it stays, and that it settles only what it shows. The second gives the first.
Where the first answer was sure, the pair gives that answer always, so the others never come (`never_another`). A run is the sum of its parts in the groups, and a part that never brings the answer `g` adds nothing to it (`others_add_nothing`). So the first answer comes as often as when it is asked alone (`it_stays`), and what a "yes" leaves is fixed (`from_one_demand`).
The first alone does not give the second: that is `a_look_that_keeps_more`.
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own
variable {n m m' : ℕ} {Γ T : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T]

/-- the second demand alone: where the first answer was sure, it makes no difference to a later one that it was asked -/
def OnlyWhatItShows (q : Runs (n + m) → Fin (n + m) → ℝ) (q' : Runs (n + m') → Fin (n + m') → ℝ) (grp : Fin n → Γ) (A : Asking n m (Γ × T)) (later : Asking n m' T) : Prop :=
  ∀ x g, NotAll x → (∀ a, grp a ≠ g → x a = []) → ∀ t, A.share q x (g, t) = later.share q' x t

theorem Asking.share_is {O : Type} [DecidableEq O] [Fintype O] (A : Asking n m O) {q : Runs (n + m) → Fin (n + m) → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) :
    ∃ N : ℕ, 0 < N ∧ (∀ x : Runs n, ∑ o, A.weight (amp x) o = N * ∑ a, normSq (amp x a)) ∧ ∀ y : Runs n, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (N * ∑ a, normSq (amp y a)) := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  exact ⟨N, N0, hN, fun y hy o => by obtain ⟨a, ha⟩ := hy; rw [h.how_often four A y ha o, hN]; rfl⟩
/-- some answer always comes -/
theorem Asking.some_answer {O : Type} [DecidableEq O] [Fintype O] (A : Asking n m O) {q : Runs (n + m) → Fin (n + m) → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) {y : Runs n} (hy : NotAll y) : ∑ o, A.share q y o = 1 := by
  obtain ⟨N, N0, hN, hs⟩ := A.share_is h four
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  simp only [hs y hy]; rw [← Finset.sum_div, hN]; exact div_self (mul_pos N0' (size_pos hy)).ne'

variable {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}

/-- where the first answer was sure, no other comes -/
theorem never_another (h : NoTrace q) (four : 4 ≤ n + m) (h' : NoTrace q') (four' : 4 ≤ n + m') (only : OnlyWhatItShows q q' grp A later) (x : Runs n) {g g' : Γ} (ne : g' ≠ g) (t : T) :
    A.weight (onlyAt grp g (amp x)) (g', t) = 0 := by
  rw [← amp_kept]
  by_cases k : NotAll (kept grp g x)
  · obtain ⟨N, N0, hN, hs⟩ := A.share_is h four
    have N0' : (0 : ℝ) < N := by exact_mod_cast N0
    have pos := mul_pos N0' (size_pos k)
    have nn : ∀ o, 0 ≤ A.share q (kept grp g x) o := fun o => by rw [hs _ k]; exact div_nonneg (A.weight_nonneg _ _) pos.le
    have one := A.some_answer h four k
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ g)] at one
    have sure : ∑ t, A.share q (kept grp g x) (g, t) = 1 := by
      rw [Finset.sum_congr rfl fun t _ => only _ g k (fun a e => if_neg e) t]; exact later.some_answer h' four' k
    have rest : ∑ g' ∈ Finset.univ.erase g, ∑ t, A.share q (kept grp g x) (g', t) = 0 := by linarith
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => Finset.sum_nonneg fun t _ => nn (g', t)).1 rest g' (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => nn (g', t)).1 a t (Finset.mem_univ t)
    rw [hs _ k, div_eq_zero_iff] at b; exact b.resolve_right pos.ne'
  · rw [not_all k]; exact A.weight_zero _

/-- the parts of a run in the groups, all together, are the run -/
theorem parts_in_groups (grp : Fin n → Γ) (z : Fin n → ℂ) : z = ∑ g, onlyAt grp g z := by
  funext a; simp [Finset.sum_apply, onlyAt]
/-- so the moments of the other groups add nothing to the answer `g` -/
theorem others_add_nothing (h : NoTrace q) (four : 4 ≤ n + m) (h' : NoTrace q') (four' : 4 ≤ n + m') (only : OnlyWhatItShows q q' grp A later) (x : Runs n) (g : Γ) (t : T) :
    A.weight (amp x) (g, t) = A.weight (onlyAt grp g (amp x)) (g, t) := by
  have go : ∀ S : Finset Γ, g ∉ S → A.weight (onlyAt grp g (amp x) + ∑ g' ∈ S, onlyAt grp g' (amp x)) (g, t) = A.weight (onlyAt grp g (amp x)) (g, t) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert b S hb ih =>
      intro hg
      have gb : g ≠ b := fun e => hg (e ▸ Finset.mem_insert_self _ _)
      rw [Finset.sum_insert hb, add_comm (onlyAt grp b (amp x)), ← add_assoc, A.adds_nothing _ _ _ (never_another h four h' four' only x gb t)]
      exact ih fun e => hg (Finset.mem_insert_of_mem e)
  have := go (Finset.univ.erase g) (Finset.notMem_erase _ _)
  rwa [Finset.add_sum_erase _ (fun g' => onlyAt grp g' (amp x)) (Finset.mem_univ g), ← parts_in_groups] at this

/-- **the second demand gives the first:** if the record settles only what it shows, then the first answer comes as often as when it is asked alone, whatever is asked later -/
theorem it_stays (h : NoTrace q) (four : 4 ≤ n + m) (h' : NoTrace q') (four' : 4 ≤ n + m') (only : OnlyWhatItShows q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) : ∑ t, A.share q x (g, t) = alone q grp x g := by
  obtain ⟨N, N0, hN, hs⟩ := A.share_is h four
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have all : ∑ t, A.weight (onlyAt grp g (amp x)) (g, t) = N * ∑ a, normSq (onlyAt grp g (amp x) a) := by
    have := hN (kept grp g x); rw [amp_kept, Fintype.sum_prod_type] at this
    rwa [Finset.sum_eq_single g (fun g' _ ne => Finset.sum_eq_zero fun t _ => never_another h four h' four' only x ne t) (by simp)] at this
  simp only [hs x x0, others_add_nothing h four h' four' only]
  rw [← Finset.sum_div, all, alone_is h four grp x0]; exact mul_div_mul_left _ _ N0'.ne'
/-- both demands of `WhatAYesLeaves` from the second -/
theorem in_turn (h : NoTrace q) (four : 4 ≤ n + m) (h' : NoTrace q') (four' : 4 ≤ n + m') (only : OnlyWhatItShows q q' grp A later) : InTurn q q' grp A later :=
  ⟨fun _ x0 g => it_stays h four h' four' only x0 g, only⟩
/-- **what a "yes" leaves, from one demand** -/
theorem from_one_demand (h : NoTrace q) (four : 4 ≤ n + m) (h' : NoTrace q') (four' : 4 ≤ n + m') (only : OnlyWhatItShows q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) (t : T) :
    A.share q x (g, t) = alone q grp x g * later.share q' (kept grp g x) t :=
  what_a_yes_leaves h four (in_turn h four h' four' only) x0 g t
/-- the first demand alone doesn't give the second -/
theorem the_first_is_not_enough : ∃ (k : ℕ) (A : Asking 2 (k + k) (Unit × Bool)), ∀ (q : Runs (2 + (k + k)) → Fin (2 + (k + k)) → ℝ) (q' : Runs (2 + 2) → Fin (2 + 2) → ℝ), NoTrace q → NoTrace q' → 4 ≤ 2 + (k + k) →
    (∀ x, NotAll x → ∀ g, ∑ t, A.share q x (g, t) = alone q (fun _ => ()) x g) ∧ ¬ OnlyWhatItShows q q' (fun _ => ()) A mirrorOfTwo := by
  obtain ⟨k, A, hA⟩ := a_look_that_keeps_more
  refine ⟨k, A, fun q q' h h' four => ?_⟩
  obtain ⟨a, b, c⟩ := hA q q' h h' four
  refine ⟨a, fun only => ?_⟩
  have there : NotAll onceEach := ⟨0, by have : comesTo (onceEach 0) = 1 + I := by simp [onceEach, comesTo, Simple.val]
                                         rw [this]; exact one_I⟩
  have := only onceEach () there (fun _ e => absurd rfl e) true
  rw [b, c] at this; norm_num at this
end Minimal.Stages.Own

#print axioms Minimal.Stages.Own.it_stays
#print axioms Minimal.Stages.Own.from_one_demand
#print axioms Minimal.Stages.Own.the_first_is_not_enough
