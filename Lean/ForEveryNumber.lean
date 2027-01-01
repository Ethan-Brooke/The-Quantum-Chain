/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import EveryQuestion
import InTheLongRun
import BornFromOneSymmetry
import WhatIsDoneToOne
import OverlapFromPlaces
import OneDemandIsEnough
import ThreeNotReduced
import PairNotReduced
import RatesByTheirTotal
import FairGivesTheRest
import Paper

/-!
**What the article says of questions, pairs and overlaps, from its own conditions and for every number of strips.**
`WhatAYesLeaves`, `OneDemandIsEnough`, `WhatIsDoneToOne`, `OverlapFromPlaces`, `ThreeNotReduced` and `PairNotReduced` ask that a run leaves no trace in the sense of `WhatIsDoneElsewhere`, and four strips or more. They use both for one thing only, that the shares are the squares (`Sq`). From the conditions (T1) to (T4) of the article that holds for any number of strips (`Traces.NoTrace.the_squares`). So here the same is proved from `Sq` (sections 1 to 4), and then said of runs that leave no trace in the sense of the article (section 5).
Section 7 has two sentences on the conditions themselves. The last section says of the two systems of the Bell test that their shares are frequencies, from the symmetry of outcomes alone.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Every
open Simple (turn val)

/-- the shares are the squares, wherever not everything cancels -/
def Sq {n : ℕ} (q : Runs n → Fin n → ℝ) : Prop := ∀ {x : Runs n}, NotAll x → ∀ c, q x c = shares x c

/-! ## 1. Questions, and what a "yes" leaves -/

section Questions
variable {n m m' : ℕ} {Γ T O : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T] [DecidableEq O]

/-- **how often each answer comes,** by the four rules alone: the squares at the places that say so, out of all the squares -/
theorem how_often [Fintype O] {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Sq q) (A : Asking n m O) (x : Runs n) {a₀ : Fin n} (x0 : comesTo (x a₀) ≠ 0) (o : O) :
    A.share q x o = A.weight (fun a => comesTo (x a)) o / ∑ o, A.weight (fun a => comesTo (x a)) o := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  have pos : 0 < ∑ o, A.weight (fun a => comesTo (x a)) o := by
    rw [hN]; refine mul_pos (by exact_mod_cast N0) (Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a₀, Finset.mem_univ _, normSq_pos.2 x0⟩)
  have all : ∑ o, A.weight (fun a => comesTo (x a)) o = ∑ s, normSq (comesTo (allOf A.doings (withSpare m x) s)) := by
    simp only [Asking.weight, comesTo_done]; exact Finset.sum_fiberwise _ _ _
  obtain ⟨s₀, hs⟩ : ∃ s, comesTo (allOf A.doings (withSpare m x) s) ≠ 0 := by
    by_contra no; push Not at no; rw [all] at pos; simp [no] at pos
  unfold Asking.share
  rw [Finset.sum_congr rfl fun s _ => h ⟨_, hs⟩ s, all]
  unfold shares; rw [← Finset.sum_div]; simp only [Asking.weight, comesTo_done]

omit [Fintype Γ] in
/-- the group alone comes as often as its squares -/
theorem alone_is {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Sq q) (grp : Fin n → Γ) {x : Runs n} (x0 : NotAll x) (g : Γ) :
    alone q grp x g = (∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a) := by
  obtain ⟨a₀, ha⟩ := x0
  have h0 : comesTo (withSpare m x (Fin.castAdd m a₀)) ≠ 0 := by rw [comesTo_spare]; simpa [spread] using ha
  have total : ∑ s, normSq (comesTo (withSpare m x s)) = ∑ a, normSq (amp x a) := by
    rw [Fin.sum_univ_add]; simp [comesTo_spare, spread, amp]
  unfold alone; rw [Finset.sum_congr rfl fun a _ => h ⟨_, h0⟩ _]; unfold shares
  rw [← Finset.sum_div, total, Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : grp a = g <;> simp [e, onlyAt, comesTo_spare, spread, amp]

theorem share_is {O : Type} [DecidableEq O] [Fintype O] (A : Asking n m O) {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Sq q) :
    ∃ N : ℕ, 0 < N ∧ (∀ x : Runs n, ∑ o, A.weight (amp x) o = N * ∑ a, normSq (amp x a)) ∧ ∀ y : Runs n, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (N * ∑ a, normSq (amp y a)) := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  exact ⟨N, N0, hN, fun y hy o => by obtain ⟨a, ha⟩ := hy; rw [how_often h A y ha o, hN]; rfl⟩

/-- some answer always comes -/
theorem some_answer {O : Type} [DecidableEq O] [Fintype O] (A : Asking n m O) {q : Runs (n + m) → Fin (n + m) → ℝ} (h : Sq q) {y : Runs n} (hy : NotAll y) : ∑ o, A.share q y o = 1 := by
  obtain ⟨N, N0, hN, hs⟩ := share_is A h
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  simp only [hs y hy]; rw [← Finset.sum_div, hN]; exact div_self (mul_pos N0' (size_pos hy)).ne'

/-- **what a "yes" leaves.** The first answer is `g` as often as when it is asked alone; and from there on all goes as if only the places of `g` had had their moments -/
theorem what_a_yes_leaves {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} (h : Sq q) {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}
    (I : InTurn q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) (t : T) : A.share q x (g, t) = alone q grp x g * later.share q' (kept grp g x) t := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have share : ∀ {y : Runs n}, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (N * ∑ a, normSq (amp y a)) := fun {y} hy o => by
    obtain ⟨a, ha⟩ := hy; rw [how_often h A y ha o, hN]; rfl
  -- the others never bring the answer `g`
  have others : A.weight (amp (dropped grp g x)) (g, t) = 0 := by
    by_cases d : NotAll (dropped grp g x)
    · have none : alone q grp (dropped grp g x) g = 0 := by
        rw [alone_is h grp d]
        have : ∀ a, onlyAt grp g (amp (dropped grp g x)) a = 0 := fun a => by by_cases e : grp a = g <;> simp [onlyAt, amp, dropped, e, comesTo]
        simp [this]
      have pos := mul_pos N0' (size_pos d)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by rw [share d]; exact div_nonneg (A.weight_nonneg _ _) pos.le).1 ((I.stays _ d g).trans none) t (Finset.mem_univ t)
      rw [share d, div_eq_zero_iff] at this; exact this.resolve_right pos.ne'
    · rw [not_all d]; exact A.weight_zero _
  have only : A.weight (amp x) (g, t) = A.weight (amp (kept grp g x)) (g, t) := by
    rw [amp_split grp g x]; exact A.adds_nothing _ _ _ others
  have X := size_pos x0
  rw [share x0, only, alone_is h grp x0, ← amp_kept]
  by_cases k : NotAll (kept grp g x)
  · have K := size_pos k
    rw [← I.only_what_it_shows _ g k (fun a e => if_neg e) t, share k]; field_simp
  · rw [not_all k, A.weight_zero]; simp

/-- asked again, the answer is the same -/
theorem asked_again {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} (h : Sq q) {grp : Fin n → Γ} {A : Asking n m (Γ × Γ)} {later : Asking n m' Γ}
    (I : InTurn q q' grp A later) (again : ∀ y, NotAll y → ∀ g, later.share q' y g = alone q grp y g) {x : Runs n} (x0 : NotAll x) (g g' : Γ) : A.share q x (g, g') = if g' = g then alone q grp x g else 0 := by
  rw [what_a_yes_leaves h I x0]
  by_cases k : NotAll (kept grp g x)
  · rw [again _ k, alone_is h grp k]
    have : ∀ a, onlyAt grp g' (amp (kept grp g x)) a = if g' = g then amp (kept grp g x) a else 0 := fun a => by
      by_cases e : grp a = g' <;> by_cases f : g' = g
      · simp [onlyAt, e, f]
      · have : grp a ≠ g := fun k => f (e.symm.trans k)
        simp [onlyAt, f, amp, kept, this, comesTo]
      · have : grp a ≠ g := fun k => e (k.trans f.symm)
        simp [onlyAt, e, amp, kept, this, comesTo]
      · simp [onlyAt, e, f]
    split_ifs with f
    · simp only [this, if_pos f]; rw [div_self (size_pos k).ne', mul_one]
    · simp [this, f]
  · rw [alone_is h grp x0, ← amp_kept, not_all k]; simp

/-- **for every later question there is such a pair,** and it comes down to where it's found -/
theorem such_a_pair_can_be_asked [Inhabited Γ] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ (q : Runs (n + (k + k)) → Fin (n + (k + k)) → ℝ) (q' : Runs (n + m') → Fin (n + m') → ℝ), Sq q → Sq q' → InTurn q q' grp A later := by
  obtain ⟨k, A, C, C0, hA⟩ := the_pair grp later
  obtain ⟨N, N0, hN⟩ := in_all_at (Γ := Γ) later
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  refine ⟨k, A, fun q q' h h' => ?_⟩
  have total : ∀ x : Runs n, ∑ o, A.weight (amp x) o = C * (N * ∑ a, normSq (amp x a)) := fun x => by
    rw [Fintype.sum_prod_type]; simp only [hA, ← Finset.mul_sum, hN, sizes]
  have share : ∀ {y : Runs n}, NotAll y → ∀ g t, A.share q y (g, t) = later.weight (onlyAt grp g (amp y)) t / (N * ∑ a, normSq (amp y a)) := fun {y} hy g t => by
    obtain ⟨a, ha⟩ := hy; rw [how_often h A y ha]
    show A.weight (amp y) (g, t) / ∑ o, A.weight (amp y) o = _
    rw [total, hA]; exact mul_div_mul_left _ _ C0.ne'
  refine ⟨fun x x0 g => ?_, fun x g x0 none t => ?_⟩
  · simp only [share x0]; rw [← Finset.sum_div, hN, alone_is h grp x0]; exact mul_div_mul_left _ _ N0'.ne'
  · have same : kept grp g x = x := by funext a; by_cases e : grp a = g <;> simp [kept, e, none]
    have tot := hN grp g x; rw [← amp_kept, same] at tot
    rw [share x0, ← amp_kept, same]
    obtain ⟨a, ha⟩ := x0; rw [how_often h' later x ha]
    show _ = later.weight (amp x) t / ∑ t, later.weight (amp x) t
    rw [tot]

/-- **a look that says nothing, and yet keeps which of two places it was,** meets the first demand: its record stays. But the mirror after it finds the first place half the time; and without the look, or after one that keeps no more than it shows, always -/
theorem a_look_that_keeps_more : ∃ (k : ℕ) (A : Asking 2 (k + k) (Unit × Bool)), ∀ (q : Runs (2 + (k + k)) → Fin (2 + (k + k)) → ℝ) (q' : Runs (2 + 2) → Fin (2 + 2) → ℝ), Sq q → Sq q' →
    (∀ x, NotAll x → ∀ g, ∑ t, A.share q x (g, t) = alone q (fun _ => ()) x g) ∧ A.share q onceEach ((), true) = 1 / 2 ∧ mirrorOfTwo.share q' onceEach true = 1 := by
  obtain ⟨k, A, C, C0, hA⟩ := with_a_trace_of_which (fun _ : Fin 2 => ()) mirrorOfTwo
  refine ⟨k, A, fun q q' h h' => ?_⟩
  have two : ∀ (x : Runs 2) (a : Fin 2), ∑ t, mirrorOfTwo.weight (onlyAt id a (amp x)) t = 2 * normSq (amp x a) := fun x a => by
    rw [← amp_kept, mirror_in_all, amp_kept]; fin_cases a <;> simp [onlyAt, Fin.sum_univ_two]
  have total : ∀ x : Runs 2, ∑ t, A.weight (amp x) ((), t) = 2 * C * ∑ a, normSq (amp x a) := fun x => by
    simp only [hA, Finset.filter_true]; rw [← Finset.mul_sum, Finset.sum_comm]; simp only [two]; rw [← Finset.mul_sum]; ring
  have total' : ∀ x : Runs 2, ∑ o, A.weight (amp x) o = 2 * C * ∑ a, normSq (amp x a) := fun x => by rw [Fintype.sum_prod_type]; simpa using total x
  have share : ∀ {y : Runs 2}, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (2 * C * ∑ a, normSq (amp y a)) := fun {y} hy o => by
    obtain ⟨a, ha⟩ := hy; rw [how_often h A y ha o]; show A.weight (amp y) o / ∑ o, A.weight (amp y) o = _; rw [total']
  have v : ∀ a, amp onceEach a = 1 + I := fun a => by simp [amp, onceEach, comesTo, val]
  have v2 : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
  have there : NotAll onceEach := ⟨0, by have := v 0; rw [amp] at this; rw [this]; exact one_I⟩
  refine ⟨fun x x0 g => ?_, ?_, ?_⟩
  · simp only [share x0]; rw [← Finset.sum_div, total, alone_is h _ x0]
    have : onlyAt (fun _ : Fin 2 => ()) g (amp x) = amp x := by funext a; simp [onlyAt]
    have p := size_pos x0
    rw [this, div_self p.ne']; exact div_self (by positivity)
  · rw [share there, hA]; simp [mirror_yes, onlyAt, v, v2, Fin.sum_univ_two]; field_simp; norm_num
  · obtain ⟨a, ha⟩ := there
    rw [how_often h' mirrorOfTwo onceEach ha]
    show mirrorOfTwo.weight (amp onceEach) true / ∑ t, mirrorOfTwo.weight (amp onceEach) t = 1
    rw [mirror_in_all, mirror_yes]; simp only [v, v2, Fin.sum_univ_two]; simp [normSq_apply]; norm_num

variable {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}

/-- where the first answer was sure, no other comes -/
theorem never_another (h : Sq q) (h' : Sq q') (only : OnlyWhatItShows q q' grp A later) (x : Runs n) {g g' : Γ} (ne : g' ≠ g) (t : T) :
    A.weight (onlyAt grp g (amp x)) (g', t) = 0 := by
  rw [← amp_kept]
  by_cases k : NotAll (kept grp g x)
  · obtain ⟨N, N0, hN, hs⟩ := share_is A h
    have N0' : (0 : ℝ) < N := by exact_mod_cast N0
    have pos := mul_pos N0' (size_pos k)
    have nn : ∀ o, 0 ≤ A.share q (kept grp g x) o := fun o => by rw [hs _ k]; exact div_nonneg (A.weight_nonneg _ _) pos.le
    have one := some_answer A h k
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ g)] at one
    have sure : ∑ t, A.share q (kept grp g x) (g, t) = 1 := by
      rw [Finset.sum_congr rfl fun t _ => only _ g k (fun a e => if_neg e) t]; exact some_answer later h' k
    have rest : ∑ g' ∈ Finset.univ.erase g, ∑ t, A.share q (kept grp g x) (g', t) = 0 := by linarith
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => Finset.sum_nonneg fun t _ => nn (g', t)).1 rest g' (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩)
    have b := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => nn (g', t)).1 a t (Finset.mem_univ t)
    rw [hs _ k, div_eq_zero_iff] at b; exact b.resolve_right pos.ne'
  · rw [not_all k]; exact A.weight_zero _

/-- so the moments of the other groups add nothing to the answer `g` -/
theorem others_add_nothing (h : Sq q) (h' : Sq q') (only : OnlyWhatItShows q q' grp A later) (x : Runs n) (g : Γ) (t : T) :
    A.weight (amp x) (g, t) = A.weight (onlyAt grp g (amp x)) (g, t) := by
  have go : ∀ S : Finset Γ, g ∉ S → A.weight (onlyAt grp g (amp x) + ∑ g' ∈ S, onlyAt grp g' (amp x)) (g, t) = A.weight (onlyAt grp g (amp x)) (g, t) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert b S hb ih =>
      intro hg
      have gb : g ≠ b := fun e => hg (e ▸ Finset.mem_insert_self _ _)
      rw [Finset.sum_insert hb, add_comm (onlyAt grp b (amp x)), ← add_assoc, A.adds_nothing _ _ _ (never_another h h' only x gb t)]
      exact ih fun e => hg (Finset.mem_insert_of_mem e)
  have := go (Finset.univ.erase g) (Finset.notMem_erase _ _)
  rwa [Finset.add_sum_erase _ (fun g' => onlyAt grp g' (amp x)) (Finset.mem_univ g), ← parts_in_groups] at this

/-- **the second demand gives the first:** if the record settles only what it shows, then the first answer comes as often as when it is asked alone, whatever is asked later -/
theorem it_stays (h : Sq q) (h' : Sq q') (only : OnlyWhatItShows q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) : ∑ t, A.share q x (g, t) = alone q grp x g := by
  obtain ⟨N, N0, hN, hs⟩ := share_is A h
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have all : ∑ t, A.weight (onlyAt grp g (amp x)) (g, t) = N * ∑ a, normSq (onlyAt grp g (amp x) a) := by
    have := hN (kept grp g x); rw [amp_kept, Fintype.sum_prod_type] at this
    rwa [Finset.sum_eq_single g (fun g' _ ne => Finset.sum_eq_zero fun t _ => never_another h h' only x ne t) (by simp)] at this
  simp only [hs x x0, others_add_nothing h h' only]
  rw [← Finset.sum_div, all, alone_is h grp x0]; exact mul_div_mul_left _ _ N0'.ne'

/-- both demands of `WhatAYesLeaves` from the second -/
theorem in_turn (h : Sq q) (h' : Sq q') (only : OnlyWhatItShows q q' grp A later) : InTurn q q' grp A later :=
  ⟨fun _ x0 g => it_stays h h' only x0 g, only⟩

/-- **what a "yes" leaves, from one demand** -/
theorem from_one_demand (h : Sq q) (h' : Sq q') (only : OnlyWhatItShows q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) (t : T) :
    A.share q x (g, t) = alone q grp x g * later.share q' (kept grp g x) t :=
  what_a_yes_leaves h (in_turn h h' only) x0 g t

/-- the first demand alone doesn't give the second -/
theorem the_first_is_not_enough : ∃ (k : ℕ) (A : Asking 2 (k + k) (Unit × Bool)), ∀ (q : Runs (2 + (k + k)) → Fin (2 + (k + k)) → ℝ) (q' : Runs (2 + 2) → Fin (2 + 2) → ℝ), Sq q → Sq q' →
    (∀ x, NotAll x → ∀ g, ∑ t, A.share q x (g, t) = alone q (fun _ => ()) x g) ∧ ¬ OnlyWhatItShows q q' (fun _ => ()) A mirrorOfTwo := by
  obtain ⟨k, A, hA⟩ := a_look_that_keeps_more
  refine ⟨k, A, fun q q' h h' => ?_⟩
  obtain ⟨a, b, c⟩ := hA q q' h h'
  refine ⟨a, fun only => ?_⟩
  have there : NotAll onceEach := ⟨0, by have : comesTo (onceEach 0) = 1 + I := by simp [onceEach, comesTo, Simple.val]
                                         rw [this]; exact one_I⟩
  have := only onceEach () there (fun _ e => absurd rfl e) true
  rw [b, c] at this; norm_num at this
end Questions

/-! ## 2. Two systems -/

section Systems
open Minimal.Stages.Own.Two
variable {a b m m' : ℕ} {Γ T : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T] {q : Runs (a * b) → Fin (a * b) → ℝ}

theorem found_as_the_squares (h : Sq q) {x : Runs (a * b)} (x0 : NotAll x) (s : Fin (a * b)) : q x s = normSq (amp x s) / ∑ s, normSq (amp x s) := by
  obtain ⟨s₀, h0⟩ := x0; rw [h ⟨_, h0⟩ s]; rfl

theorem second_is (h : Sq q) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) : atSecond q x j = sizeAt x j / ∑ j, sizeAt x j := by
  unfold atSecond; rw [Finset.sum_congr rfl fun i _ => found_as_the_squares h x0 _, ← Finset.sum_div, in_all_sizes]; rfl

/-- **What is done to one leaves no trace at the other.** If nothing is lost in it, the second is found at each of its places as often as before -/
theorem no_trace_at_the_other (h : Sq q) {F : List (Doing a)} (hF : NothingLost F) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) :
    atSecond q (allOf (F.map (toFirst b)) x) j = atSecond q x j := by
  obtain ⟨N, N0, hN⟩ := id hF
  rw [second_is h (still_there (first_loses_nothing hF) x0), second_is h x0]
  simp only [size_done hN, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by exact_mod_cast N0.ne')

/-- **Asked, and not told.** Let the first be asked in which group of its places it is, and let there be a record that settles only what it shows. Then ask the second anything. All the first's answers together, the second's answers come as often as if nobody had asked the first -/
theorem asked_and_not_told {q : Runs (a * b + m) → Fin (a * b + m) → ℝ} {q' : Runs (a * b + 0) → Fin (a * b + 0) → ℝ} (h : Sq q) (h' : Sq q')
    (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) {A : Asking (a * b) m (Γ × T)}
    (only : OnlyWhatItShows q q' (byFirst b γ) A (askSecond a K hK ans)) {x : Runs (a * b)} (x0 : NotAll x) (t : T) :
    ∑ g, A.share q x (g, t) = (askSecond a K hK ans).share q' x t := by
  obtain ⟨N, N0, -, hs⟩ := share_is (askSecond a K hK ans) h'
  have N0' : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have X := (size_pos x0).ne'
  have term : ∀ g, A.share q x (g, t) = (askSecond a K hK ans).weight (onlyAt (byFirst b γ) g (amp x)) t / (N * ∑ s, normSq (amp x s)) := fun g => by
    rw [from_one_demand h h' only x0, alone_is h _ x0, ← amp_kept]
    by_cases k : NotAll (kept (byFirst b γ) g x)
    · have Y := (size_pos k).ne'
      rw [hs _ k]; field_simp
    · rw [not_all k, Asking.weight_zero]; simp
  rw [Finset.sum_congr rfl fun g _ => term g, ← Finset.sum_div, groups_add, hs x x0]

theorem alike_is {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : Sq q) (K L : Fin 2 → Fin 2 → G) (w : ∃ i j, meet K L i j ≠ 0) :
    Two.alike q K L = ((∑ i, sq (meet K L i i) : ℤ) : ℝ) / ((∑ j, ∑ i, sq (meet K L i j) : ℤ) : ℝ) := by
  have ns : ∀ i j, normSq (amp (Two.asked K L) (Two.two i j)) = 32 * sq (meet K L i j) := fun i j => by
    rw [asked_comes, normSq_mul, normSq_mul, normSq_num]
    have : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
    have f : normSq 4 = 16 := by simp; norm_num
    rw [this, f]; ring
  have x0 : NotAll (Two.asked K L) := by
    obtain ⟨i, j, ne⟩ := w
    refine ⟨Two.two i j, ?_⟩
    have := asked_comes K L i j
    unfold amp at this; rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) one_I) fun e => ne (num_inj (e.trans num_zero.symm))
  unfold Two.alike
  rw [Finset.sum_congr rfl fun i _ => found_as_the_squares h x0 _, ← Finset.sum_div, all_pairs]
  simp only [ns, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num)]; push_cast; rfl

/-- **the shares:** alike 9 times in 10, 9 in 10, 8 in 10, and 2 in 10 -/
theorem the_four_shares {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : Sq q) :
    Two.alike q (askFirstOne false) (askOther false) = 9 / 10 ∧ Two.alike q (askFirstOne false) (askOther true) = 9 / 10 ∧
    Two.alike q (askFirstOne true) (askOther false) = 8 / 10 ∧ Two.alike q (askFirstOne true) (askOther true) = 2 / 10 := by
  have go : ∀ (K L : Fin 2 → Fin 2 → G) (u v : ℤ), (∃ i j, meet K L i j ≠ 0) → ∑ i, sq (meet K L i i) = u → ∑ j, ∑ i, sq (meet K L i j) = v → Two.alike q K L = (u : ℝ) / v := fun K L u v w e f => by rw [alike_is h K L w, e, f]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [go _ _ 18 20 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 18 20 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 32 40 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 8 40 (by decide) (by decide) (by decide)]; norm_num

/-- **Not each by itself.** There is no set of cases in which each one's answer is settled whatever is asked of the other, and whose fractions are these shares. If the answers are settled beforehand at all, then in some single case the answer of the one goes by what the other is asked, though no count of answers at the one will ever show it -/
theorem not_each_by_itself {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : Sq q) :
    ¬ ∃ (Λ : Type) (_ : Fintype Λ) (f g : Bool → Λ → Fin 2), ∀ s t, ((Finset.univ.filter fun c => f s c = g t c).card : ℝ) / Fintype.card Λ = Two.alike q (askFirstOne s) (askOther t) := by
  rintro ⟨Λ, _, f, g, e⟩
  obtain ⟨a1, a2, a3, a4⟩ := the_four_shares h
  have e1 := (e false false).trans a1
  have e2 := (e false true).trans a2
  have e3 := (e true false).trans a3
  have e4 := (e true true).trans a4
  have c0 : (0 : ℝ) < Fintype.card Λ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Λ) with z | p
    · rw [z] at e1; norm_num at e1
    · exact_mod_cast p
  have count : (Finset.univ.filter fun c => f false c = g false c).card + (Finset.univ.filter fun c => f false c = g true c).card + (Finset.univ.filter fun c => f true c = g false c).card
      ≤ 2 * Fintype.card Λ + (Finset.univ.filter fun c => f true c = g true c).card := by
    have twice : 2 * Fintype.card Λ = ∑ _c : Λ, 2 := by simp [mul_comm]
    rw [twice]; simp only [Finset.card_filter]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with h1 h2 h3 h4 <;> simp_all
  have count' : ((Finset.univ.filter fun c => f false c = g false c).card : ℝ) + (Finset.univ.filter fun c => f false c = g true c).card + (Finset.univ.filter fun c => f true c = g false c).card
      ≤ 2 * Fintype.card Λ + (Finset.univ.filter fun c => f true c = g true c).card := by exact_mod_cast count
  rw [div_eq_iff c0.ne'] at e1 e2 e3 e4
  linarith

/-- **What can be told for certain takes places.** If a question put to a raw occupant with `k` places can name each of the cases `D` for certain, each for some run, then there are no more cases than places -/
theorem no_more_cases_than_places {k m : ℕ} {D : Type} [Fintype D] [DecidableEq D] {q : Runs (k + m) → Fin (k + m) → ℝ} (h : Sq q)
    (A : Asking k m D) (x : D → Runs k) (x0 : ∀ d, NotAll (x d)) (sure : ∀ d, A.share q (x d) d = 1) : Fintype.card D ≤ k := by
  obtain ⟨N, N0, -, hs⟩ := share_is A h
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  -- no other answer ever comes
  have none : ∀ d d', d' ≠ d → A.weight (amp (x d)) d' = 0 := fun d d' ne => by
    have pos := mul_pos N0' (size_pos (x0 d))
    have nn : ∀ o, 0 ≤ A.share q (x d) o := fun o => by rw [hs _ (x0 d)]; exact div_nonneg (A.weight_nonneg _ _) pos.le
    have one := some_answer A h (x0 d)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), sure d] at one
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => nn o).1 (by linarith) d' (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩)
    rw [hs _ (x0 d), div_eq_zero_iff] at z; exact z.resolve_right pos.ne'
  have some : ∀ d, A.weight (amp (x d)) d ≠ 0 := fun d e => by
    have := sure d; rw [hs _ (x0 d), e, zero_div] at this; exact zero_ne_one this
  let L : Fin (k + m) → (Fin k → ℂ) →ₗ[ℂ] ℂ := fun s =>
    { toFun := fun z => sums A.doings (spread m z) s
      map_add' := fun y z => by rw [spread_add, sums_add]
      map_smul' := fun c z => by rw [spread_smul, sums_smul]; rfl }
  have ind : LinearIndependent ℂ fun d => amp (x d) := by
    refine Fintype.linearIndependent_iff.2 fun g hg d => ?_
    obtain ⟨s, hs', ne⟩ : ∃ s, A.answer s = d ∧ L s (amp (x d)) ≠ 0 := by
      by_contra no; push Not at no
      exact some d (Finset.sum_eq_zero fun s hs' => normSq_eq_zero.2 (no s (Finset.mem_filter.1 hs').2))
    have k0 := congrArg (L s) hg
    rw [map_sum, map_zero, Finset.sum_eq_single d (fun d' _ dd => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => normSq_nonneg _).1 (none d' d (Ne.symm dd)) s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
      rw [map_smul, show L s (amp (x d')) = 0 from normSq_eq_zero.1 this, smul_zero]) (by simp), map_smul, smul_eq_mul] at k0
    exact (mul_eq_zero.1 k0).resolve_right ne
  simpa using ind.fintype_card_le_finrank

/-- **A place for each pair.** Let two together be one raw occupant with `k` places. If one can ask at once where the first is and where the second is, and each pair of answers is certain for some run, then there are at least as many places as pairs. As many places as the two have singly is not enough, but for two and two -/
theorem a_place_for_each_pair {k m : ℕ} {q : Runs (k + m) → Fin (k + m) → ℝ} (h : Sq q)
    (A : Asking k m (Fin a × Fin b)) (x : Fin a × Fin b → Runs k) (x0 : ∀ d, NotAll (x d)) (sure : ∀ d, A.share q (x d) d = 1) : a * b ≤ k := by
  simpa using no_more_cases_than_places h A x x0 sure
end Systems

/-! ## 3. Questions that aren't of this kind -/

section Three
open Plain Minimal.Stages.Own.ThreeGap
variable {m : ℕ} {q : Runs (3+m) → Fin (3+m) → ℝ} {O : Type} [DecidableEq O] [Fintype O]

theorem three_lists (h : Sq q) (A : Asking 3 m O) (o : O) :
    5 * A.share q z o + A.share q x o = 4 * A.share q u o + 2 * A.share q y o := by
  have hu : amp x + amp y = amp u := by
    funext i; fin_cases i <;> simp [amp,x,y,u,comesTo]
  have v : amp x + amp y + amp y = amp z := by
    funext i; fin_cases i <;> (simp [amp,x,y,z,comesTo,Simple.val]; try ring)
  have r := A.it_goes_in_pairs (amp x) (amp y) (amp y) o
  have d : A.weight (amp y + amp y) o = 4 * A.weight (amp y) o := by
    rw [← two_smul ℂ (amp y)]
    simp only [Asking.weight,spread_smul,sums_smul,normSq_mul,← Finset.mul_sum]
    norm_num [normSq_apply]
  rw [v,hu,d] at r
  obtain ⟨N,N0,S⟩ := A.in_all
  have p : (0:ℝ) < N := by exact_mod_cast N0
  have share : ∀ {w : Runs 3}, NotAll w → A.share q w o * (N * ∑ i, normSq (amp w i)) = A.weight (amp w) o := by
    intro w hw
    have pos := mul_pos p (size_pos hw)
    obtain ⟨a,ha⟩ := hw
    rw [how_often h A w ha,S w]
    exact div_mul_cancel₀ _ pos.ne'
  have e1 := share bx
  have e2 := share byy
  have e3 := share bu
  have e4 := share bz
  have s1 : ∑ i, normSq (amp x i) = 2 := by
    rw [Fin.sum_univ_three, show amp x 2 = 0 by rfl]
    norm_num [amp,x,comesTo,Simple.val,normSq_apply]
  have s2 : ∑ i, normSq (amp y i) = 2 := by
    rw [Fin.sum_univ_three, show amp y 2 = 0 by rfl]
    norm_num [amp,y,comesTo,Simple.val,normSq_apply]
  have s3 : ∑ i, normSq (amp u i) = 4 := by
    rw [Fin.sum_univ_three, show amp u 2 = 0 by rfl]
    norm_num [amp,u,comesTo,Simple.val,normSq_apply]
  have s4 : ∑ i, normSq (amp z i) = 10 := by
    rw [Fin.sum_univ_three, show amp z 2 = 0 by rfl]
    norm_num [amp,z,comesTo,Simple.val,normSq_apply]
  rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4
  apply mul_right_cancel₀ p.ne'
  linear_combination (r + e4 + e1 - 2 * e3 - 2 * e2) / 2

theorem three_floor (h : Sq q) (A : Asking 3 m O) (o : O) :
    ∃ w ∈ [x,y,u,z], (1:ℝ)/3 ≤ |A.share q w o - other w 0| := by
  by_contra! H
  obtain ⟨a,b,c,d⟩ := targets
  have s := abs_lt.mp (H x (by simp))
  have t := abs_lt.mp (H y (by simp))
  have ui := abs_lt.mp (H u (by simp))
  have v := abs_lt.mp (H z (by simp))
  rw [a] at s; rw [b] at t; rw [c] at ui; rw [d] at v
  linarith only [three_lists h A o,s.2,t.1,ui.1,v.2]

end Three
section Pair
open Minimal.Stages.Own.PairGap
variable {m : ℕ} {q : Runs (2+m) → Fin (2+m) → ℝ} {O : Type} [DecidableEq O] [Fintype O]

theorem pair_lists (h : Sq q) (A : Asking 2 m O) (o : O) :
    5 * A.share q z o + A.share q x o = 4 * A.share q onceEach o + 2 * A.share q y o := by
  have u : amp x + amp y = amp onceEach := by
    funext i; fin_cases i <;> simp [amp,x,y,onceEach,comesTo]
  have v : amp x + amp y + amp y = amp z := by
    funext i; fin_cases i <;> simp [amp,x,y,z,comesTo]
  have r := A.it_goes_in_pairs (amp x) (amp y) (amp y) o
  have d : A.weight (amp y + amp y) o = 4 * A.weight (amp y) o := by
    rw [← two_smul ℂ (amp y)]
    simp only [Asking.weight,spread_smul,sums_smul,normSq_mul,← Finset.mul_sum]
    norm_num [normSq_apply]
  rw [v,u,d] at r
  obtain ⟨N,N0,S⟩ := A.in_all
  have p : (0:ℝ) < N := by exact_mod_cast N0
  have share : ∀ {w : Runs 2}, NotAll w → A.share q w o * (N * ∑ i, normSq (amp w i)) = A.weight (amp w) o := by
    intro w hw
    have pos := mul_pos p (size_pos hw)
    obtain ⟨a,ha⟩ := hw
    rw [how_often h A w ha,S w]
    exact div_mul_cancel₀ _ pos.ne'
  have e1 := share bx
  have e2 := share byy
  have e3 := share bright
  have e4 := share bz
  have s1 : ∑ i, normSq (amp x i) = 2 := by norm_num [Fin.sum_univ_two,amp,x,comesTo,Simple.val,normSq_apply]
  have s2 : ∑ i, normSq (amp y i) = 2 := by norm_num [Fin.sum_univ_two,amp,y,comesTo,Simple.val,normSq_apply]
  have s3 : ∑ i, normSq (amp onceEach i) = 4 := by norm_num [Fin.sum_univ_two,amp,onceEach,comesTo,Simple.val,normSq_apply]
  have s4 : ∑ i, normSq (amp z i) = 10 := by norm_num [Fin.sum_univ_two,amp,z,comesTo,Simple.val,normSq_apply]
  rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4
  apply mul_right_cancel₀ p.ne'
  linear_combination (r + e4 + e1 - 2 * e3 - 2 * e2) / 2

theorem pair_floor (h : Sq q) (A : Asking 2 m O) (o : O) :
    ∃ w ∈ [x,y,onceEach,z], (1:ℝ)/20 ≤ |A.share q w o - joint w 0 true| := by
  by_contra! H
  obtain ⟨a,b,c,d⟩ := targets
  have s := abs_lt.mp (H x (by simp))
  have t := abs_lt.mp (H y (by simp))
  have u := abs_lt.mp (H onceEach (by simp))
  have v := abs_lt.mp (H z (by simp))
  rw [a] at s; rw [b] at t; rw [c] at u; rw [d] at v
  linarith only [pair_lists h A o,s.2,t.1,u.1,v.2]

end Pair

/-! ## 4. Overlaps from places -/

section Overlaps
open Minimal.Stages.Own.Overlap
open Simple (Bits zs)
variable {n m : ℕ}

/-- from the shares of any such state -/
theorem from_shares {q : Runs m → Fin m → ℝ} (h : Sq q) (e : Places n ≃ Fin m) (u v : Fin n → ℂ) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid u v s) :
    0 < q x (e (.inr 0)) ∧ ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = (star u ⬝ᵥ v).re / 2 := by
  have cc := normSq_pos.2 c0
  have k0 : normSq (comesTo (x (e (.inr 0)))) = normSq c * 2 := by rw [hx, normSq_mul]; congr 1; norm_num [laid, normSq_apply]
  have x0 : comesTo (x (e (.inr 0))) ≠ 0 := by rw [← normSq_pos, k0]; positivity
  set D := ∑ s, normSq (comesTo (x s)) with hD
  have pos : 0 < D := Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨_, Finset.mem_univ _, normSq_pos.2 x0⟩
  have sq : ∀ s, q x (e s) = normSq c * normSq (laid u v s) / D := fun s => by rw [h ⟨_, x0⟩]; unfold shares; rw [hx, normSq_mul]
  have r : q x (e (.inr 0)) = normSq c * 2 / D := by rw [sq]; congr 2; norm_num [laid, normSq_apply]
  refine ⟨by rw [r]; positivity, ?_⟩
  have d : (∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a))) = normSq c * (4 * (star u ⬝ᵥ v).re) / D := by
    simp only [sq, laid]
    rw [← difference, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [d, r]; field_simp

/-- **The overlap of two lists, from places.** It is the sum of the overlaps of all pairs of members, so the number of records in all their comparisons, less its mean -/
theorem overlap_from_places {q : Runs m → Fin m → ℝ} (h : Sq q) (e : Places n ≃ Fin m) (Q P : List (Bits n)) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid (zs Q) (zs P) s) :
    0 < q x (e (.inr 0)) ∧ ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = Minimal.cross2 Q P := by
  rw [Minimal.cross_is]; exact from_shares h e _ _ c0 hx

/-- **and with the first list stepped once, the imaginary part** of half the inner product -/
theorem and_the_imaginary_part {q : Runs m → Fin m → ℝ} (h : Sq q) (e : Places n ≃ Fin m) (Q P : List (Bits n)) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} (hx : ∀ s, comesTo (x (e s)) = c * laid (I • zs Q) (zs P) s) :
    ((∑ a, q x (e (.inl (.inl a)))) - ∑ a, q x (e (.inl (.inr a)))) / (4 * q x (e (.inr 0))) = (star (zs Q) ⬝ᵥ zs P).im / 2 := by
  rw [(from_shares h e _ _ c0 hx).2]
  congr 1
  rw [star_smul, smul_dotProduct]; simp

end Overlaps
end Minimal.Stages.Own.Every

/-! ## 5. The same, of runs that leave no trace in the sense of the article -/

namespace Minimal.Stages.Own.Two.Traces
open Minimal.Stages.Own.Every (Sq)
variable {n m m' a b : ℕ} {Γ T O : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T] [DecidableEq O] [Fintype O]

namespace NoTrace
variable {s : ∀ n, Runs n → Fin n → ℝ} (h : NoTrace s)
include h

theorem sq (N : ℕ) : Sq (s N) := fun x0 c => h.the_squares x0 c

/-- **Whoever is first.** To do something without loss to the first system and then to the second comes to the same as the other way round -/
theorem either_first {F : List (Doing a)} (hF : NothingLost F) {K : List (Doing b)} (hK : NothingLost K) {x : Runs (a * b)} (x0 : NotAll x) :
    s (a * b) (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) x)) = s (a * b) (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) x)) := by
  funext c
  rw [h.the_squares (still_there (second_loses_nothing hK) (still_there (first_loses_nothing hF) x0)),
    h.the_squares (still_there (first_loses_nothing hF) (still_there (second_loses_nothing hK) x0))]
  exact congrFun (whoever_is_first the_squares_keep_them F K x) c

/-- **What is done to the first system isn't noticed at the second,** and nor is it if something is done to the second as well, before or after -/
theorem not_noticed_at_the_other {F : List (Doing a)} (hF : NothingLost F) {K : List (Doing b)} (hK : NothingLost K) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) :
    atSecond (s (a * b)) (allOf (F.map (toFirst b)) x) j = atSecond (s (a * b)) x j ∧
    atSecond (s (a * b)) (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) x)) j = atSecond (s (a * b)) (allOf (K.map (toSecond a)) x) j ∧
    atSecond (s (a * b)) (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) x)) j = atSecond (s (a * b)) (allOf (K.map (toSecond a)) x) j := by
  have k := h.apart_any hF (still_there (second_loses_nothing (a := a) hK) x0) j
  exact ⟨h.apart_any hF x0 j, by rw [← k]; unfold atSecond; rw [h.either_first hF hK x0], k⟩

/-- **Asked, and not told.** The first system is asked for its group, and the record settles only what it shows. All its answers together, the second system's answers come as often as if nobody had asked the first -/
theorem as_if_nobody_had_asked (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) {A : Asking (a * b) m (Γ × T)}
    (only : OnlyWhatItShows (s (a * b + m)) (s (a * b + 0)) (byFirst b γ) A (askSecond a K hK ans)) {x : Runs (a * b)} (x0 : NotAll x) (t : T) :
    ∑ g, A.share (s (a * b + m)) x (g, t) = (askSecond a K hK ans).share (s (a * b + 0)) x t :=
  Every.asked_and_not_told (h.sq _) (h.sq _) γ K hK ans only x0 t

/-- **The two of the Bell test:** alike 9 times in 10, 9 in 10, 8 in 10 and 2 in 10; and there is no set of cases, the same for all four, in which each one's answer is settled whatever is asked of the other and whose fractions are these -/
theorem the_two_of_the_test :
    (alike (s (2 * 2)) (askFirstOne false) (askOther false) = 9 / 10 ∧ alike (s (2 * 2)) (askFirstOne false) (askOther true) = 9 / 10 ∧
      alike (s (2 * 2)) (askFirstOne true) (askOther false) = 8 / 10 ∧ alike (s (2 * 2)) (askFirstOne true) (askOther true) = 2 / 10) ∧
    ¬ ∃ (Λ : Type) (_ : Fintype Λ) (f g : Bool → Λ → Fin 2), ∀ u t, ((Finset.univ.filter fun c => f u c = g t c).card : ℝ) / Fintype.card Λ = alike (s (2 * 2)) (askFirstOne u) (askOther t) :=
  ⟨Every.the_four_shares (h.sq _), Every.not_each_by_itself (h.sq _)⟩

/-- **A strip for each pair.** If one can ask at once where the first is and where the second is, and each pair of answers is certain for some run, there are at least as many strips as pairs -/
theorem a_strip_for_each_pair {k : ℕ} (A : Asking k m (Fin a × Fin b)) (x : Fin a × Fin b → Runs k) (x0 : ∀ d, NotAll (x d)) (sure : ∀ d, A.share (s (k + m)) (x d) d = 1) : a * b ≤ k :=
  Every.a_place_for_each_pair (h.sq _) A x x0 sure

/-- **How often an answer comes:** as often as the squares at its strips, out of all the squares -/
theorem an_answer_comes (A : Asking n m O) {x : Runs n} (x0 : NotAll x) (o : O) :
    A.share (s (n + m)) x o = A.weight (fun a => comesTo (x a)) o / ∑ o, A.weight (fun a => comesTo (x a)) o := by
  obtain ⟨_, ha⟩ := x0; exact Every.how_often (h.sq _) A x ha o

/-- **and so it comes as the rates of the question say,** the rates of quantum theory's form that belong to it -/
theorem as_the_rates_say (A : Asking n m O) (F : List (Place n)) (F0 : comes F ≠ 0) (o : O) :
    A.share (s (n + m)) (atStrips F) o = (A.asked.answer o).often F / ∑ o, (A.asked.answer o).often F := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 F0
  have := h.an_answer_comes A (x := atStrips F) ⟨a, by rw [congrFun (comes_at F) a]; exact ha⟩ o
  rwa [comes_at] at this

open Totals in
/-- if the total of the rates is the squares, times a number, each rate is the rate of the question, times a number -/
theorem fixed_scale (A : Asking n m O) (ν : O → List (Place n) → ℝ) (nn : ∀ o F, 0 ≤ ν o F)
    (same : ∀ F, comes F ≠ 0 → ∀ o, ν o F / total ν F = A.share (s (n + m)) (atStrips F) o)
    {c : ℝ} (cal : ∀ F, total ν F = c * ∑ s, normSq (comes F s)) :
    ∃ k : ℝ, ∀ o F, ν o F = k * (A.asked.answer o).often F := by
  obtain ⟨N,N0,hN⟩ := A.in_all
  have nz : (0:ℝ) < N := by exact_mod_cast N0
  refine ⟨c / N, fun o F => ?_⟩
  by_cases van : total ν F = 0
  · have u : ν o F = 0 := le_antisymm (by
      rw [← van]
      exact Finset.single_le_sum (fun i _ => nn i F) (Finset.mem_univ o)) (nn o F)
    rw [u]
    by_cases z : comes F = 0
    · change 0 = c / N * A.weight (comes F) o
      rw [z,A.weight_zero,mul_zero]
    · obtain ⟨a,ha⟩ := Function.ne_iff.1 z
      have pos : 0 < ∑ s, normSq (comes F s) :=
        Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩
      have zc := (mul_eq_zero.mp ((cal F).symm.trans van)).resolve_right pos.ne'
      rw [zc,zero_div,zero_mul]
  have live : comes F ≠ 0 := by
    intro f
    apply van
    simp [cal F,f]
  have E := (same F live o).trans (h.as_the_rates_say A F live o)
  have H : (∑ i, (A.asked.answer i).often F) = N * ∑ s, normSq (comes F s) := by
    have t := hN (atStrips F)
    rw [comes_at F] at t
    simp only [congrFun (comes_at F)] at t
    exact t
  rw [H,cal F] at E
  obtain ⟨a,ha⟩ := Function.ne_iff.1 live
  have pos : 0 < ∑ s, normSq (comes F s) :=
    Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩
  rw [cal F] at van
  have r := (div_eq_div_iff van (mul_pos nz pos).ne').mp E
  rw [div_mul_eq_mul_div,eq_div_iff nz.ne']
  apply mul_right_cancel₀ pos.ne'
  linear_combination r

open Totals in
/-- **Rates that are given beforehand.** Let their shares be those of a question, and let their total keep no time and not change by a step of one strip or an exchange. Then the moments contribute singly and in pairs to every rate if and only if they do so to the total -/
theorem the_total_decides (A : Asking n m O) (ν : O → List (Place n) → ℝ) (nn : ∀ o F, 0 ≤ ν o F) (time : NoTime (total ν))
    (step : ∀ s F, total ν (oneOn s F) = total ν F) (swap : ∀ s t F, total ν (swapped s t F) = total ν F)
    (same : ∀ F, comes F ≠ 0 → ∀ o, ν o F / total ν F = A.share (s (n + m)) (atStrips F) o) :
    (∀ o, InPairs (ν o)) ↔ InPairs (total ν) := by
  constructor
  · intro ans a b c
    simp only [total, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => ans o a b c
  · intro p
    obtain ⟨c, cal⟩ := in_all p time (fun F => Finset.sum_nonneg fun o _ => nn o F) step swap
    exact calibrated_pairs ν A (h.fixed_scale A ν nn same cal)

/-- **The shares of the rule for three strips that isn't the squares are those of no question, and not nearly so.** Whatever is asked, some one of four runs is answered off by a third or more -/
theorem no_question_has_them (A : Asking 3 m O) (o : O) : ∃ w ∈ [ThreeGap.x, ThreeGap.y, ThreeGap.u, ThreeGap.z], (1 : ℝ) / 3 ≤ |A.share (s (3 + m)) w o - Plain.other w 0| :=
  Every.three_floor (h.sq _) A o

/-- **What a "yes" leaves.** The record settles only what it shows. Then the first answer comes as often as its squares, whatever is asked later, and the pair of answers comes as often as the first answer, times how often the later one comes if only the moments of that group are there -/
theorem what_is_left_by_a_yes {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T} (only : OnlyWhatItShows (s (n + m)) (s (n + m')) grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) :
    ∑ t, A.share (s (n + m)) x (g, t) = (∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a) ∧
    ∀ t, A.share (s (n + m)) x (g, t) = (∑ a, normSq (onlyAt grp g (amp x) a)) / (∑ a, normSq (amp x a)) * later.share (s (n + m')) (kept grp g x) t :=
  ⟨by rw [Every.it_stays (h.sq _) (h.sq _) only x0, Every.alone_is (h.sq _) grp x0],
    fun t => by rw [Every.from_one_demand (h.sq _) (h.sq _) only x0, Every.alone_is (h.sq _) grp x0]⟩

/-- **If the same is asked again, the answer is the same.** The record settles only what it shows, and the later question is the first one once more -/
theorem the_same_again {grp : Fin n → Γ} {A : Asking n m (Γ × Γ)} {later : Asking n m' Γ} (only : OnlyWhatItShows (s (n + m)) (s (n + m')) grp A later)
    (again : ∀ y, NotAll y → ∀ g, later.share (s (n + m')) y g = alone (s (n + m)) grp y g) {x : Runs n} (x0 : NotAll x) (g g' : Γ) :
    A.share (s (n + m)) x (g, g') = if g' = g then (∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a) else 0 := by
  rw [Every.asked_again (h.sq _) (Every.in_turn (h.sq _) (h.sq _) only) again x0, Every.alone_is (h.sq _) grp x0]

omit h in
/-- **for every later question there is a question for the pair of answers** whose first record settles only what it shows. It is the same for all shares that leave no trace -/
theorem there_is_such_a_pair [Inhabited Γ] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ s : ∀ n, Runs n → Fin n → ℝ, NoTrace s → OnlyWhatItShows (s (n + (k + k))) (s (n + m')) grp A later := by
  obtain ⟨k, A, hA⟩ := Every.such_a_pair_can_be_asked grp later
  exact ⟨k, A, fun s h => (hA _ _ (h.sq _) (h.sq _)).only_what_it_shows⟩

omit h in
/-- **It isn't enough that the first answer comes as often as alone.** For two strips in one group and a half-silvered mirror there is a question for the pair that meets this, and gives one answer half the time, which the mirror alone gives always -/
theorem the_first_alone_is_not_enough : ∃ (k : ℕ) (A : Asking 2 (k + k) (Unit × Bool)), ∀ s : ∀ n, Runs n → Fin n → ℝ, NoTrace s →
    (∀ x, NotAll x → ∀ g, ∑ t, A.share (s (2 + (k + k))) x (g, t) = alone (s (2 + (k + k))) (fun _ => ()) x g) ∧
    A.share (s (2 + (k + k))) onceEach ((), true) = 1 / 2 ∧ mirrorOfTwo.share (s (2 + 2)) onceEach true = 1 := by
  obtain ⟨k, A, hA⟩ := Every.a_look_that_keeps_more
  exact ⟨k, A, fun s h => hA _ _ (h.sq _) (h.sq _)⟩

/-- **The products of two questions asked apart are those of no one question, and not nearly so.** Some one of four runs is answered off by a twentieth or more -/
theorem no_question_has_the_products (A : Asking 2 m O) (o : O) : ∃ w ∈ [PairGap.x, PairGap.y, onceEach, PairGap.z], (1 : ℝ) / 20 ≤ |A.share (s (2 + m)) w o - PairGap.joint w 0 true| :=
  Every.pair_floor (h.sq _) A o

/-- **The overlap of two lists, from shares,** the real part and, with the first list stepped once, the imaginary part -/
theorem the_overlap (e : Overlap.Places n ≃ Fin m) (Q P : List (Simple.Bits n)) {c : ℂ} (c0 : c ≠ 0) {x : Runs m} :
    ((∀ i, comesTo (x (e i)) = c * Overlap.laid (Simple.zs Q) (Simple.zs P) i) → 0 < s m x (e (.inr 0)) ∧
      ((∑ a, s m x (e (.inl (.inl a)))) - ∑ a, s m x (e (.inl (.inr a)))) / (4 * s m x (e (.inr 0))) = Minimal.cross2 Q P) ∧
    ((∀ i, comesTo (x (e i)) = c * Overlap.laid (I • Simple.zs Q) (Simple.zs P) i) →
      ((∑ a, s m x (e (.inl (.inl a)))) - ∑ a, s m x (e (.inl (.inr a)))) / (4 * s m x (e (.inr 0))) = (star (Simple.zs Q) ⬝ᵥ Simple.zs P).im / 2) :=
  ⟨fun hx => Every.overlap_from_places (h.sq _) e Q P c0 hx, fun hx => Every.and_the_imaginary_part (h.sq _) e Q P c0 hx⟩
end NoTrace

/-! ## 6. One repetition after another -/

open Filter Topology in
/-- **Words.** Let the runs leave no trace in the limit, and let the repetitions be fresh. Then every word of answers comes as often as the squares, multiplied, for any number of strips and any length -/
theorem every_word {W : Often.World} (h : NoTraceInTries W) (fresh : Often.TriesTogether W) {k : ℕ} (x : Runs n) (hx : NotAll x) (p : Fin k → Fin n) :
    Tendsto (Often.far (Often.Word (W.found x hx) p)) atTop (𝓝 (∏ j, shares x (p j))) := by
  have always : (∀ j, Often.Word (W.found x hx) p j) → ∏ j, shares x (p j) = 1 → Tendsto (Often.far (Often.Word (W.found x hx) p)) atTop (𝓝 (∏ j, shares x (p j))) := fun al e => by
    rw [e]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    classical
    unfold Often.far; rw [Finset.filter_true_of_mem fun j _ => al j, Finset.card_range, div_self this]
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · exact always (fun _ i => i.elim0) (by simp)
  rcases Nat.lt_or_ge n 2 with n2 | n2
  · have n1 : n = 1 := by obtain ⟨i, _⟩ := hx; have := i.isLt; omega
    subst n1
    refine always (fun _ _ => Subsingleton.elim _ _) (Finset.prod_eq_one fun j _ => ?_)
    have := Often.shares_one hx; rw [Fin.sum_univ_one] at this; rwa [Subsingleton.elim (p j) 0]
  · refine Often.every_word' (fun {n} _ x hx c => in_the_long_run h x hx c) fresh ?_ x hx p
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left n2 2
      _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

open Filter Topology in
/-- **and the last answers tell nothing of the next,** for any number of strips -/
theorem the_next {W : Often.World} (h : NoTraceInTries W) (fresh : Often.TriesTogether W) {k : ℕ} (x : Runs n) (hx : NotAll x) (p : Fin k → Fin n) (some : ∀ j, comesTo (x (p j)) ≠ 0) (c : Fin n) :
    Tendsto (fun M => Often.far (fun j => Often.Word (W.found x hx) p j ∧ W.found x hx (j + k) = c) M / Often.far (Often.Word (W.found x hx) p) M) atTop (𝓝 (shares x c)) := by
  have a := every_word h fresh x hx (Fin.snoc p c : Fin (k + 1) → Fin n)
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at a
  have ne : ∏ j, shares x (p j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => div_ne_zero (fun e => some j (normSq_eq_zero.1 e)) (size_pos hx).ne'
  have := a.div (every_word h fresh x hx p) ne
  rw [mul_div_cancel_left₀ _ ne] at this
  refine this.congr fun M => ?_
  simp only [Pi.div_apply]; congr 2; funext j; exact propext (Often.word_then _ p c j)

/-! ## 7. Two sentences on the conditions themselves -/

/-- the rule of `ThreeStrips` for three strips, and the squares for every other number -/
noncomputable def butThree : ∀ n, Runs n → Fin n → ℝ := fun n => if h : n = 3 then h ▸ Plain.other else shares
theorem butThree_three : butThree 3 = Plain.other := by simp [butThree]
theorem butThree_other {n : ℕ} (h : n ≠ 3) : butThree n = shares := by simp [butThree, h]

/-- **(T2) doesn't follow from the other three.** These shares keep (T1), (T3) and (T4). If one of three strips has two equal moments, another a single one and the third none, the first is never found, though its weight is 4/5 -/
theorem a_rule_for_three : One butThree ∧ ARound butThree ∧ Elsewhere butThree ∧ ¬ Nearly.SameRun butThree ∧ butThree 3 twoOne 0 = 0 ∧ shares twoOne 0 = 4 / 5 := by
  have q := the_squares_leave_none
  have t := Plain.three_are_not_enough
  have a1 : One butThree := fun n x x0 => by
    by_cases h : n = 3
    · subst h; rw [butThree_three]; obtain ⟨i, hi⟩ := x0; exact t.one x i hi
    · rw [butThree_other h]; exact q.one n x x0
  have a3 : ARound butThree := fun n y i y0 hi => by
    by_cases h : n = 3
    · subst h; rw [butThree_three]; exact t.round y i hi
    · rw [butThree_other h]; exact q.round n y i y0 hi
  have a4 : Elsewhere butThree := fun n F c lost hc x x0 => by
    by_cases h : n = 3
    · subst h; rw [butThree_three]; exact t.elsewhere F c lost hc x
    · rw [butThree_other h]; exact q.elsewhere n F c lost hc x x0
  have z : butThree 3 twoOne 0 = 0 := by rw [butThree_three]; exact congrFun Plain.once_and_twice.1 0
  refine ⟨a1, a3, a4, fun a2 => ?_, z, twoOne_first⟩
  have := (NoTrace.mk a1 a2 a3 a4).the_squares twoOne_left 0
  rw [z, twoOne_first] at this; norm_num at this

/-- **A fair apparatus that asks a system where it is gives shares that leave no trace.** The parts of its conditions that belong to the strips are the squares, and these keep all four conditions -/
theorem a_fair_apparatus_leaves_none {m : ℕ → ℕ} {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)} (w : Minimal.Fair σ) (hσ : ∀ n, Simple.Joined (σ n)) :
    ∃ s : ∀ n, Runs n → Fin n → ℝ, NoTrace s ∧ ∀ n (x : Runs n), NotAll x → ∃ (T : Minimal.Trial n) (a : Minimal.Asked σ T) (e : T.ι ≃ Fin n),
      (∀ i r, Simple.zs (T.left i) r = if r = e i then 4 * comesTo (x r) else 0) ∧ ∀ i, Minimal.part (w.out a) i = s n x (e i) :=
  ⟨fun _ => shares, the_squares_leave_none, fun _ x x0 => Minimal.Rest.fair_finds_by_the_squares w hσ x x0⟩
end Minimal.Stages.Own.Two.Traces

/-! ## 8. The Bell test, from the symmetry of outcomes -/

namespace Minimal.OneSymmetry
open Minimal.Stages

/-- **One pair of measurements, made again and again.** Let outcomes with which the same is left come equally often. Then each pair of answers comes, in the long run, as often as its weight. Nothing else is granted, not even that the frequencies settle -/
theorem one_pair_again_and_again [Movers] {m n : ℕ} (hσ : ∀ n, Simple.Joined (Movers.mv n)) (comes : ∀ {n : ℕ} {T : Trial n}, Asked (fun n => Movers.mv n) T → ℕ → T.ι)
    (h : EquallyOften (fun n => Movers.mv n) comes) (P : Fam (m * n)) (live : Simple.self P ≠ 0) (s : MainPaper.Side m) (t : MainPaper.Side n) (k : Bool × Bool) :
    RateOf (fun j => (comes (MainPaper.askBoth P live s t) j).2) k (MainPaper.shareBoth P s t k) := by
  obtain ⟨v, e⟩ := LongRun.to_the_old (⟨comes, h⟩ : LongRun.OneClause _) hσ
  have q := (Paper.theorem27 (m := m) (n := n)).2.2.2.2.2 v P live s t k
  rw [e] at q; exact q
end Minimal.OneSymmetry
