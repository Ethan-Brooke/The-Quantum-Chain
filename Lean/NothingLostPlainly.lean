/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsDoneElsewhere

/-!
**What "nothing is lost" asks.**

The test of `WhatIsDoneElsewhere` is taken on the sums: there and back, each strip comes to what it came to, `N` times over. The sum already counts two that cancel as nothing.
Said plainly it is this: there and back, each strip has just what it had, `N` times over, whole rounds aside (`ComesBack`).
**If nothing tells which two signals came together, the plain saying is enough** and the squares follow (`Raw.the_squares`). Taken twice, whatever loses nothing by the sums comes back plainly (`twice_it_comes_back`).
**If that is told, it is not enough.** The squares and one square more keep every rule, a round goes unnoticed, and yet two that cancel do count (`two_that_cancel_are_found`).
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own.Plain
open Simple (turn val)
variable {n : ℕ}

/-- the single signals of some moments: which side, and what was seen. Which two came together is not told by them -/
def told (l : List (Bool × Bool)) : List (Bool × Bool) := l.flatMap fun m => [(false, m.1), (true, m.2)]
/-- **alike,** as far as the single signals tell -/
def Alike (l r : List (Bool × Bool)) : Prop := (told l).Perm (told r)
def rounds (k : ℕ) : List (Bool × Bool) := (List.replicate k cycle).flatten
def times (N : ℕ) (l : List (Bool × Bool)) : List (Bool × Bool) := (List.replicate N l).flatten

theorem told_count (l : List (Bool × Bool)) : (told l).count (false, true) = l.count (true, true) + l.count (true, false) ∧ (told l).count (false, false) = l.count (false, true) + l.count (false, false) ∧
    (told l).count (true, true) = l.count (true, true) + l.count (false, true) ∧ (told l).count (true, false) = l.count (true, false) + l.count (false, false) := by
  induction l with
  | nil => simp [told]
  | cons m l ih =>
    have c : told (m :: l) = [(false, m.1), (true, m.2)] ++ told l := by simp [told]
    obtain ⟨p, r⟩ := m
    rw [c]; simp only [List.count_append, List.count_cons]
    cases p <;> cases r <;> simp <;> omega
theorem alike_iff (l r : List (Bool × Bool)) : Alike l r ↔ l.count (true, true) + l.count (true, false) = r.count (true, true) + r.count (true, false) ∧ l.count (false, true) + l.count (false, false) = r.count (false, true) + r.count (false, false) ∧
    l.count (true, true) + l.count (false, true) = r.count (true, true) + r.count (false, true) ∧ l.count (true, false) + l.count (false, false) = r.count (true, false) + r.count (false, false) := by
  obtain ⟨a, b, c, d⟩ := told_count l; obtain ⟨a', b', c', d'⟩ := told_count r
  unfold Alike; rw [List.perm_iff_count, ← a, ← b, ← c, ← d, ← a', ← b', ← c', ← d']
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4⟩ m => ?_⟩
  obtain ⟨p, r⟩ := m; cases p <;> cases r <;> assumption
theorem perm_alike {l r : List (Bool × Bool)} (h : l.Perm r) : Alike l r := h.flatMap_right _
theorem alike_sum {l r : List (Bool × Bool)} (h : Alike l r) : comesTo l = comesTo r := by
  obtain ⟨a, b, c, d⟩ := (alike_iff l r).1 h
  have e1 : (l.count (true, true) : ℤ) - l.count (false, false) = r.count (true, true) - r.count (false, false) := by omega
  have e2 : (l.count (false, true) : ℤ) - l.count (true, false) = r.count (false, true) - r.count (true, false) := by omega
  rw [by_counts l, by_counts r, e1, e2]
theorem rounds_nothing (k : ℕ) : comesTo (rounds k) = 0 := by
  induction k with
  | zero => simp [rounds, comesTo]
  | succ k ih => rw [rounds, List.replicate_succ, List.flatten_cons, comesTo_two, comesTo_cycle, zero_add]; exact ih
theorem times_sum (N : ℕ) (l : List (Bool × Bool)) : comesTo (times N l) = N * comesTo l := by
  induction N with
  | zero => simp [times, comesTo]
  | succ k ih => rw [times, List.replicate_succ, List.flatten_cons, comesTo_two]; rw [times] at ih; rw [ih]; push_cast; ring
theorem times_count (N : ℕ) (l : List (Bool × Bool)) (m : Bool × Bool) : (times N l).count m = N * l.count m := by
  simp [times, List.count_flatten]

/-- **two lists with one sum, each taken twice, are alike** but for whole rounds -/
theorem alike_twice {l r : List (Bool × Bool)} (e : comesTo l = comesTo r) : ∃ j k, Alike ((l ++ l) ++ rounds j) ((r ++ r) ++ rounds k) := by
  rw [by_counts, by_counts r] at e
  obtain ⟨e1, e2⟩ := one_way_only e
  refine ⟨((r.count (true, true) : ℤ) + r.count (true, false) - (l.count (true, true) + l.count (true, false))).toNat,
    (-((r.count (true, true) : ℤ) + r.count (true, false) - (l.count (true, true) + l.count (true, false)))).toNat, ?_⟩
  rw [alike_iff]; simp only [List.count_append, rounds, count_rounds]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 1. Said plainly -/

/-- **there and back, each strip has just what it had,** `N` times over, whole rounds aside. `like` says what is told of a list of moments -/
def ComesBack (like : List (Bool × Bool) → List (Bool × Bool) → Prop) (F : List (Doing n)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ x s, ∃ j k, like (allOf (F.map Doing.back) (allOf F x) s ++ rounds j) (times N (x s) ++ rounds k)

theorem by_the_sums {F : List (Doing n)} (h : ComesBack Alike F) : NothingLost F := by
  obtain ⟨N, N0, h⟩ := h
  refine ⟨N, N0, fun x s => ?_⟩
  obtain ⟨j, k, e⟩ := h x s
  have := alike_sum e
  rwa [comesTo_two, comesTo_two, rounds_nothing, rounds_nothing, add_zero, add_zero, times_sum] at this
theorem moments_by_the_sums {F : List (Doing n)} (h : ComesBack List.Perm F) : NothingLost F :=
  by_the_sums <| h.imp fun _ ⟨p, h⟩ => ⟨p, fun x s => (h x s).imp fun _ h => h.imp fun _ => perm_alike⟩

/-- **whatever loses nothing by the sums comes back plainly if it is taken twice** -/
theorem twice_it_comes_back {F : List (Doing n)} (h : NothingLost F) : ComesBack Alike (F ++ F) := by
  obtain ⟨N, N0, h⟩ := h
  refine ⟨2 * (2 * N), by omega, fun x s => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = allOf (F.map Doing.back) (allOf F x) s := ⟨_, rfl⟩
  have four : ∀ m, (allOf ((F ++ F).map Doing.back) (allOf (F ++ F) x) s).count m = 4 * L.count m := fun m => by
    have back2 : ∀ y : Runs n, allOf ((F ++ F).map Doing.back) y s = allOf (F.map Doing.back) y s ++ allOf (F.map Doing.back) y s := fun y => by simp [allOf]
    have on2 : allOf (F ++ F) x = fun s => allOf F x s ++ allOf F x s := by funext t; simp [allOf]
    have sum2 : ∀ (H : List (Doing n)) (y : Runs n), (allOf H (fun s => y s ++ y s) s).count m = 2 * (allOf H y s).count m := fun H y => by
      induction H with
      | nil => simp [allOf]
      | cons P H ih => simp only [allOf, List.flatMap_cons, List.count_append, List.map_append] at ih ⊢; rw [ih]; ring
    rw [back2, List.count_append, on2, sum2, hL]; ring
  obtain ⟨j, k, e⟩ := alike_twice (l := L ++ L) (r := times (2 * N) (x s)) (by rw [comesTo_two, hL, h, times_sum]; push_cast; ring)
  refine ⟨j, k, ?_⟩
  rw [alike_iff] at e ⊢
  simp only [List.count_append, times_count, four] at e ⊢
  obtain ⟨a, b, c, d⟩ := e
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- **the rules for a raw occupant,** said plainly. `like` says what is told of the moments of a strip -/
structure Raw (like : List (Bool × Bool) → List (Bool × Bool) → Prop) (q : Runs n → Fin n → ℝ) : Prop where
  /-- no more is told of the moments than `like` says -/
  told : ∀ x y, (∀ s, like (x s) (y s)) → q x = q y
  /-- a round more at a strip that is there goes unnoticed -/
  round : ∀ x s, x s ≠ [] → q (Function.update x s (x s ++ cycle)) = q x
  /-- a strip without a moment isn't found -/
  nothing : ∀ x s, x s = [] → q x s = 0
  /-- unless everything cancels, it's found, and at just one strip -/
  one : ∀ x s, comesTo (x s) ≠ 0 → ∑ o, q x o = 1
  /-- **what's done among the other places leaves no trace at this one**, if there and back each strip has just what it had -/
  elsewhere : ∀ F c, ComesBack like F → LeftAlone F c → ∀ x, q (allOf F x) c = q x c

namespace Raw
variable {q : Runs n → Fin n → ℝ} (h : Raw Alike q)
include h

theorem taken_twice (F : List (Doing n)) (c : Fin n) (lost : NothingLost F) (hc : LeftAlone F c) (x : Runs n) : q (fun s => allOf F x s ++ allOf F x s) c = q x c := by
  rw [← h.elsewhere (F ++ F) c (twice_it_comes_back lost) (fun P hP => hc P (by simpa using hP)) x]
  congr 1; funext s; simp [allOf]
theorem beside (x : Runs n) (c : Fin n) : q (fun s => x s ++ x s) c = q x c := by
  have := h.taken_twice [⟨1, fun _ => 0⟩] c (nothing_lost (N := 1) one_pos fun z => by funext s; simp [sums, Doing.back, one_back]) (by intro P hP; simp at hP; rw [hP]; rfl) x
  rw [← this]; congr 1; funext s; simp [allOf]
/-- **so the rules of `WhatIsDoneElsewhere` hold** -/
theorem no_trace : NoTrace q where
  order x y e := h.told x y fun s => perm_alike (e s)
  round := h.round
  nothing := h.nothing
  one := h.one
  elsewhere F c lost hc x := by rw [← h.taken_twice F c lost hc x, h.beside]
/-- **and the squares follow,** on four strips or more -/
theorem the_squares (four : 4 ≤ n) (x : Runs n) {s₀ : Fin n} (x0 : comesTo (x s₀) ≠ 0) (c : Fin n) : q x c = shares x c := h.no_trace.the_squares four x x0 c
end Raw

/-- **the squares keep the rules** -/
theorem the_squares_are_raw : Raw Alike (shares (n := n)) where
  told x y e := by unfold shares; simp only [fun s => alike_sum (e s)]
  round := the_squares_keep_them.round
  nothing := the_squares_keep_them.nothing
  one := the_squares_keep_them.one
  elsewhere F c lost hc x := the_squares_keep_them.elsewhere F c (by_the_sums lost) hc x

/-! ## 2. If it is told which two signals came together -/

/-- both sides alike count for one, and unlike for one less -/
def evens (l : List (Bool × Bool)) : ℝ := (l.map fun m => if m.1 = m.2 then (1 : ℝ) else -1).sum
theorem evens_two (l r : List (Bool × Bool)) : evens (l ++ r) = evens l + evens r := by simp [evens]
theorem evens_steps (k : ℕ) (l : List (Bool × Bool)) : evens (l.map turn^[k]) = (-1) ^ k * evens l := by
  have one : ∀ l : List (Bool × Bool), evens (l.map turn) = -evens l := fun l => by
    induction l with
    | nil => simp [evens]
    | cons m l ih =>
      have c : ∀ (m : Bool × Bool) l, evens (m :: l) = (if m.1 = m.2 then 1 else -1) + evens l := fun m l => by simp [evens]
      rw [List.map_cons, c, c, ih]; obtain ⟨p, r⟩ := m; cases p <;> cases r <;> simp [turn] <;> ring
  induction k with
  | zero => simp
  | succ k ih =>
    have : l.map turn^[k + 1] = (l.map turn^[k]).map turn := by rw [List.map_map]; congr 1; funext m; exact Function.iterate_succ_apply' _ _ _
    rw [this, one, ih]; ring
theorem evens_rounds (k : ℕ) : evens (rounds k) = 0 := by
  induction k with
  | zero => simp [rounds, evens]
  | succ k ih =>
    rw [rounds, List.replicate_succ, List.flatten_cons, evens_two]; rw [rounds] at ih; rw [ih]
    simp [evens, cycle, turn]
theorem evens_times (N : ℕ) (l : List (Bool × Bool)) : evens (times N l) = N * evens l := by
  induction N with
  | zero => simp [times, evens]
  | succ k ih => rw [times, List.replicate_succ, List.flatten_cons, evens_two]; rw [times] at ih; rw [ih]; push_cast; ring
/-- what a list of doings makes of these numbers -/
def signed (F : List (Doing n)) (z : Fin n → ℝ) : Fin n → ℝ := fun s => (F.map fun P => (-1) ^ P.steps s * z (P.src s)).sum
theorem evens_allOf (F : List (Doing n)) (x : Runs n) (s : Fin n) : evens (allOf F x s) = signed F (fun s => evens (x s)) s := by
  induction F with
  | nil => simp [allOf, signed, evens]
  | cons P F ih =>
    simp only [allOf, signed, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [evens_two, ih, evens_steps]
theorem signed_back (F : List (Doing n)) (a b : Fin n → ℝ) : ∑ s, signed F a s * b s = ∑ s, a s * signed (F.map Doing.back) b s := by
  induction F with
  | nil => simp [signed]
  | cons P F ih =>
    have one : ∑ s, ((-1) ^ P.steps s * a (P.src s)) * b s = ∑ s, a s * ((-1) ^ (3 * P.steps (P.src.symm s)) * b (P.src.symm s)) := by
      rw [← Equiv.sum_comp P.src (fun s => a s * ((-1) ^ (3 * P.steps (P.src.symm s)) * b (P.src.symm s)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : ((-1 : ℝ)) ^ (3 * P.steps s) = (-1) ^ P.steps s := by rw [pow_mul]; norm_num
      rw [Equiv.symm_apply_apply, this]; ring
    simp only [signed, List.map_cons, List.sum_cons, add_mul, mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [one, ih]; rfl
theorem evens_come_back {F : List (Doing n)} {N : ℕ} (h : ∀ x s, ∃ j k, (allOf (F.map Doing.back) (allOf F x) s ++ rounds j).Perm (times N (x s) ++ rounds k)) (x : Runs n) (s : Fin n) :
    evens (allOf (F.map Doing.back) (allOf F x) s) = N * evens (x s) := by
  obtain ⟨j, k, e⟩ := h x s
  have : evens (allOf (F.map Doing.back) (allOf F x) s ++ rounds j) = evens (times N (x s) ++ rounds k) := (e.map _).sum_eq
  rwa [evens_two, evens_two, evens_rounds, evens_rounds, add_zero, add_zero, evens_times] at this
theorem evens_whole {F : List (Doing n)} {N : ℕ} (h : ∀ x s, evens (allOf (F.map Doing.back) (allOf F x) s) = N * evens (x s)) (x : Runs n) :
    ∑ s, evens (allOf F x s) ^ 2 = N * ∑ s, evens (x s) ^ 2 := by
  have k := signed_back F (fun s => evens (x s)) (fun s => evens (allOf F x s))
  simp only [← evens_allOf, h] at k
  calc ∑ s, evens (allOf F x s) ^ 2 = ∑ s, evens (allOf F x s) * evens (allOf F x s) := Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem evens_alone {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) (x : Runs n) : evens (allOf F x c) = (F.map fun P => (-1 : ℝ) ^ P.steps c).sum * evens (x c) := by
  rw [evens_allOf, ← List.sum_map_mul_right]; unfold signed; congr 1
  exact List.map_congr_left fun P hP => by rw [hc P hP]
theorem evens_own {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) {N : ℕ} (h : ∀ x s, evens (allOf (F.map Doing.back) (allOf F x) s) = N * evens (x s)) (x : Runs n) :
    evens (allOf F x c) ^ 2 = N * evens (x c) ^ 2 := by
  let y : Runs n := Function.update (fun _ => []) c [(true, true)]
  have y0 : ∀ s, s ≠ c → allOf F y s = [] := fun s sc => by
    simp only [allOf, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
    exact fun P hP => Function.update_of_ne (fun e => sc (P.src.injective (e.trans (hc P hP).symm))) _ _
  have k := evens_whole h y
  rw [Finset.sum_eq_single c (fun s _ sc => by rw [y0 s sc]; simp [evens]) (by simp), Finset.sum_eq_single c (fun s _ sc => by simp [y, sc, evens]) (by simp), evens_alone hc] at k
  have v : evens (y c) = 1 := by simp [y, evens]
  rw [v, mul_one, one_pow, mul_one] at k
  rw [evens_alone hc, mul_pow, k]

/-- the square of the sum, and one square more -/
noncomputable def more2 (l : List (Bool × Bool)) : ℝ := normSq (comesTo l) + evens l ^ 2
/-- **the rival:** found as often as `more2` says -/
noncomputable def rival (x : Runs n) (o : Fin n) : ℝ := more2 (x o) / ∑ s, more2 (x s)
theorem more2_nonneg (l : List (Bool × Bool)) : 0 ≤ more2 l := add_nonneg (normSq_nonneg _) (sq_nonneg _)

/-- **it keeps every rule** if whole moments are what is told -/
theorem the_rival_keeps_them : Raw List.Perm (rival (n := n)) where
  told x y e := by
    have : ∀ s, more2 (x s) = more2 (y s) := fun s => by
      unfold more2; rw [show comesTo (x s) = comesTo (y s) from ((e s).map val).sum_eq, show evens (x s) = evens (y s) from ((e s).map _).sum_eq]
    unfold rival; simp only [this]
  round x s _ := by
    have : ∀ t, more2 (Function.update x s (x s ++ cycle) t) = more2 (x t) := fun t => by
      by_cases e : t = s
      · subst e; rw [Function.update_self]; unfold more2; rw [comesTo_two, comesTo_cycle, add_zero, evens_two]; congr 2; simp [evens, cycle, turn]
      · rw [Function.update_of_ne e]
    unfold rival; simp only [this]
  nothing x s e := by unfold rival more2; simp [e, comesTo, evens]
  one x s hs := by
    unfold rival; rw [← Finset.sum_div, div_self]
    intro e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => more2_nonneg _).1 e s (Finset.mem_univ s)
    exact hs (normSq_eq_zero.1 (le_antisymm (by unfold more2 at this; nlinarith [sq_nonneg (evens (x s))]) (normSq_nonneg _)))
  elsewhere F c lost hc x := by
    obtain ⟨N, N0, hN⟩ := moments_by_the_sums lost
    obtain ⟨M, M0, hM⟩ := lost
    have MN : M = N := by
      obtain ⟨j, k, e⟩ := hM (fun _ => [(true, true)]) c
      have := (e.map val).sum_eq
      change comesTo _ = comesTo _ at this
      rw [comesTo_two, comesTo_two, rounds_nothing, rounds_nothing, add_zero, add_zero, times_sum, hN] at this
      have v : comesTo [(true, true)] ≠ 0 := by simp [comesTo, val]; exact one_I
      exact_mod_cast (mul_right_cancel₀ v this).symm
    subst MN
    have E := evens_come_back hM
    unfold rival more2
    rw [Finset.sum_add_distrib, whole hN, evens_whole E, its_own hc hN, evens_own hc E, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, mul_div_mul_left _ _ (by positivity)]

/-- **and two that cancel do count.** Two that cancel at one strip, a single moment at another: found at the first 4 times in 7, where the squares say never -/
theorem two_that_cancel_are_found (a b : Fin n) (ab : a ≠ b) : rival (fun s => if s = a then pair else if s = b then [(true, true)] else []) a = 4 / 7 ∧ shares (fun s => if s = a then pair else if s = b then [(true, true)] else []) a = 0 := by
  have p : more2 pair = 4 := by unfold more2; rw [comesTo_pair]; simp [evens, pair, away, turn]; norm_num
  have o : more2 [(true, true)] = 3 := by unfold more2; simp [evens, comesTo, val, normSq_apply]; norm_num
  have z : more2 [] = 0 := by unfold more2; simp [evens, comesTo]
  constructor
  · unfold rival
    have : ∑ s, more2 (if s = a then pair else if s = b then [(true, true)] else []) = 7 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ab.symm, Finset.mem_univ b⟩), if_pos rfl, if_neg ab.symm, if_pos rfl, p, o, Finset.sum_eq_zero, add_zero]
      · norm_num
      · intro s hs; simp only [Finset.mem_erase] at hs; rw [if_neg hs.2.1, if_neg hs.1, z]
    simp only [this, if_true, p]
  · unfold shares; simp only [if_true, comesTo_pair]; simp

/-! ## 3. What breaks the sentence alone -/

/-- found by a rule `f` of what each strip comes to -/
noncomputable def byRule (f : ℂ → ℝ) (x : Runs n) (o : Fin n) : ℝ := f (comesTo (x o)) / ∑ s, f (comesTo (x s))
/-- **any rule of the sums keeps all but the sentence** -/
theorem any_rule_keeps_the_rest (f : ℂ → ℝ) (f0 : f 0 = 0) (pos : ∀ z, z ≠ 0 → 0 < f z) :
    (∀ x y : Runs n, (∀ s, Alike (x s) (y s)) → byRule f x = byRule f y) ∧ (∀ (x : Runs n) s, x s ≠ [] → byRule f (Function.update x s (x s ++ cycle)) = byRule f x) ∧
      (∀ (x : Runs n) s, x s = [] → byRule f x s = 0) ∧ ∀ (x : Runs n) s, comesTo (x s) ≠ 0 → ∑ o, byRule f x o = 1 := by
  have same : ∀ x y : Runs n, (∀ s, comesTo (x s) = comesTo (y s)) → byRule f x = byRule f y := fun x y e => by unfold byRule; simp only [e]
  refine ⟨fun x y e => same x y fun s => alike_sum (e s), fun x s _ => same _ _ fun t => ?_, fun x s e => ?_, fun x s hs => ?_⟩
  · by_cases e : t = s
    · subst e; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
    · rw [Function.update_of_ne e]
  · unfold byRule; rw [e]; simp [comesTo, f0]
  · have nn : ∀ z, 0 ≤ f z := fun z => by by_cases h : z = 0
                                          · rw [h, f0]
                                          · exact (pos z h).le
    have p : 0 < ∑ t, f (comesTo (x t)) := Finset.sum_pos' (f := fun t => f (comesTo (x t))) (fun t _ => nn (comesTo (x t))) ⟨s, Finset.mem_univ s, pos _ hs⟩
    unfold byRule; rw [← Finset.sum_div, div_self p.ne']

/-- a mirror between the first two of three strips, and the third on its own, both with a step and without -/
def aMirror : List (Doing 3) := [⟨1, ![0, 2, 0]⟩, ⟨Equiv.swap 0 1, ![0, 0, 1]⟩]
theorem a_mirror_loses_nothing : NothingLost aMirror := nothing_lost (N := 2) (by norm_num) fun z => by
  have b : ∀ s : Fin 3, (Equiv.symm (1 : Equiv.Perm (Fin 3))) s = s := fun _ => rfl
  funext s; fin_cases s
  · simp [sums, aMirror, Doing.back, b, I_six, I_pow_three]; ring
  · simp [sums, aMirror, Doing.back, b, I_six, I_pow_three]; ring
  · have sw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    simp [sums, aMirror, Doing.back, b, sw, I_six, I_pow_three]; linear_combination (-z 2) * I_mul_I
theorem a_mirror_leaves_the_third : LeftAlone aMirror 2 := by
  intro P hP; simp only [aMirror, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> decide
/-- **the fourth power notices the mirror at the third strip:** 1 in 3 before, 1 in 5 after -/
theorem the_fourth_power_notices : byRule (fun z => normSq z ^ 2) (fun _ : Fin 3 => [(true, true)]) 2 = 1 / 3 ∧ byRule (fun z => normSq z ^ 2) (allOf aMirror fun _ : Fin 3 => [(true, true)]) 2 = 1 / 5 := by
  constructor
  · unfold byRule; simp [comesTo, val, normSq_apply, Fin.sum_univ_three]; norm_num
  · unfold byRule; simp only [comesTo_allOf]
    simp [sums, aMirror, comesTo, val, normSq_apply, Fin.sum_univ_three]; norm_num
end Minimal.Stages.Own.Plain

#print axioms Minimal.Stages.Own.Plain.twice_it_comes_back
#print axioms Minimal.Stages.Own.Plain.Raw.no_trace
#print axioms Minimal.Stages.Own.Plain.Raw.the_squares
#print axioms Minimal.Stages.Own.Plain.the_squares_are_raw
#print axioms Minimal.Stages.Own.Plain.the_rival_keeps_them
#print axioms Minimal.Stages.Own.Plain.two_that_cancel_are_found
#print axioms Minimal.Stages.Own.Plain.any_rule_keeps_the_rest
#print axioms Minimal.Stages.Own.Plain.a_mirror_loses_nothing
#print axioms Minimal.Stages.Own.Plain.the_fourth_power_notices
