/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import AFiniteOccupant
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The squares follow from equations

Claim 8 of Paper 50 determines the relative frequencies of endless series. Here a number is assigned to each strip of
each run, and two conditions are imposed. The numbers of a run add up to one, and the number of a strip is unchanged by
what happens among the other strips, in the three cases of Definition S17. Then each number is the Born share
(`exact_shares`).

The conditions are equations. For a given run only finitely many of them are used, which is what an occupant with
finitely many states requires. No limit and no positivity is assumed.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Minimal.Stages.Own Minimal.Stages.Own.Two Minimal.Stages.Own.Two.Traces
open Minimal.Stages.Own.Two.Order (among among_left among_at among_not)

variable {n : ℕ}

/-- The two conditions. Each is imposed only on runs with a nonzero amplitude. -/
structure Exact (t : ∀ {n : ℕ}, Moments n → Fin n → ℝ) : Prop where
  sum : ∀ {n : ℕ} (M : Moments n), M.amplitude ≠ 0 → ∑ c, t M c = 1
  same : ∀ (k : Case) {n m : ℕ} {M : Moments n} {c : Fin n} {M' : Moments m} {c' : Fin m}, Elsewhere k M c M' c' →
    M.amplitude ≠ 0 → M'.amplitude ≠ 0 → t M' c' = t M c

variable {t : ∀ {n : ℕ}, Moments n → Fin n → ℝ}

theorem Exact.keep (T : Exact t) (d : ℕ) : ∀ (m : ℕ) (h : n ≤ m), m = n + d → ∀ (x : Runs n), NotAll x → ∀ c,
    t (among (Fin.castLEEmb h) x) (Fin.castLEEmb h c) = t x c := by
  induction d with
  | zero =>
    intro m h e x _ c
    obtain rfl : m = n := e
    have : among (Fin.castLEEmb h) x = x := by funext i; exact among_at (Fin.castLEEmb h) x i
    rw [this]; rfl
  | succ d ih =>
    intro m h e x hx c
    obtain rfl : m = n + d + 1 := e
    have last : Fin.castLEEmb (Nat.le_succ (n + d)) = (Fin.last (n + d)).succAboveEmb := by ext a; simp
    have eq : Fin.castLEEmb h = (Fin.castLEEmb (Nat.le_add_right n d)).trans (Fin.castLEEmb (Nat.le_succ (n + d))) := by ext a; simp
    have hy := among_left (Fin.castLEEmb (Nat.le_add_right n d)) hx
    have one := T.same .room (.room (among (Fin.castLEEmb (Nat.le_add_right n d)) x) (Fin.last (n + d))
      (Fin.castLEEmb (Nat.le_add_right n d) c)) ((Eighth.live _).2 hy)
      ((Eighth.live _).2 (by rw [Eighth.insert_is]; exact among_left _ hy))
    rw [Eighth.insert_is] at one
    rw [← ih _ (Nat.le_add_right n d) rfl x hx c, eq, Needed.among_trans, last]
    exact one

theorem Exact.others (T : Exact t) (four : 4 ≤ n) (F : List (Doing n)) (c : Fin n) (l : NothingLost F) (hc : LeftAlone F c)
    (x : Runs n) (hx : NotAll x) : t (allOf F x) c = t x c := by
  obtain ⟨S, k⟩ := Eighth.sum_of F
  have e : S.onMoments x = allOf F x := k.on x
  have := T.same .done (.done four S c ((Eighth.loss k).2 l) ((k.left c).2 hc) x) ((Eighth.live _).2 hx)
    ((Eighth.live _).2 (by rw [e]; exact still_there l hx))
  rwa [e] at this

theorem Exact.plain (T : Exact t) : Order.Plain (fun n => t (n := n)) := by
  constructor
  · intro n x hx; exact T.sum x ((Eighth.live _).2 hx)
  · intro n F c l hc x hx
    have hn : 0 < n := Fin.pos c
    have fixed : LeftAlone (F.map (toSecond 4)) (OneMoreRound.front n c) := by
      intro P hp
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hp
      rw [OneMoreRound.atFront]
      simp [toSecond, hc Q hQ]
    have h := T.others (by omega : 4 ≤ 4 * n) _ _ (second_loses_nothing l) fixed
      (among (OneMoreRound.front n) x) (among_left _ hx)
    rw [OneMoreRound.rows, OneMoreRound.front, T.keep (4 * n - n) _ _ (by omega) _ (still_there l hx),
      T.keep (4 * n - n) _ _ (by omega) _ hx] at h
    exact h
  · intro n m _
    exact ⟨n + m, Fin.castLEEmb (Nat.le_add_right n m), le_rfl, fun x hx c => T.keep m _ _ rfl x hx c⟩

theorem Exact.vacant (T : Exact t) (x : Runs n) (hx : NotAll x) (i : Fin n) (e : x i = []) : t x i = 0 := by
  obtain _ | n := n
  · exact i.elim0
  let y : Runs n := fun a => x (i.succAbove a)
  have xy : i.insertNth (α := fun _ => List State) [] y = x := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a, h⟩
    · rw [h, Fin.insertNth_apply_same, e]
    · rw [h, Fin.insertNth_apply_succAbove]
  have hy : NotAll y := by
    obtain ⟨j, hj⟩ := hx
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a, h⟩
    · exact absurd (by rw [h, e]; simp [comesTo]) hj
    · exact ⟨a, by rwa [h] at hj⟩
  have each : ∀ c, t x (i.succAbove c) = t y c := fun c => by
    have := T.same .room (.room y i c) ((Eighth.live _).2 hy) ((Eighth.live _).2 (by rw [xy]; exact hx))
    rwa [xy] at this
  have a := T.sum x ((Eighth.live _).2 hx)
  have b := T.sum y ((Eighth.live _).2 hy)
  rw [Fin.sum_univ_succAbove _ i, Finset.sum_congr rfl fun c _ => each c, b] at a
  linarith

/-- **The squares follow from the equations.** -/
theorem exact_shares (T : Exact t) (M : Moments n) (h : M.amplitude ≠ 0) (c : Fin n) :
    t M c = ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2 := by
  have s : ‖M.amplitude c‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2 = shares M c := by
    simp only [← Complex.normSq_eq_norm_sq]; rfl
  rw [s]
  have hx := (Eighth.live M).1 h
  have p := T.plain
  have big : ∀ {m : ℕ}, 4 ≤ m → ∀ (z : Runs m), NotAll z → ∀ j, t z j = shares z j := by
    intro m hm z hz j
    refine Minimal.Stages.Own.Two.Often.the_squares_from_one (s := t (n := m))
      (fun _ _ h perm => p.the_order_is_nothing h perm) ?_ (fun y i hy hi => T.vacant y hy i hi) (p.one m) (p.elsewhere m) hm hz j
    intro y i hy hi
    have hz : NotAll (Function.update y i (y i ++ cycle)) := by
      obtain ⟨k, hk⟩ := hy
      refine ⟨k, ?_⟩
      by_cases e : k = i
      · subst e; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
      · rwa [Function.update_of_ne e]
    have others : ∀ c, c ≠ i → t (Function.update y i (y i ++ cycle)) c = t y c := fun c hc =>
      T.same .round (.round hm y i c (Ne.symm hc) hi) ((Eighth.live _).2 hy) ((Eighth.live _).2 hz)
    funext c
    by_cases e : c = i
    · subst e
      have a := T.sum _ ((Eighth.live _).2 hz)
      have b := T.sum _ ((Eighth.live _).2 hy)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at a b
      rw [Finset.sum_congr rfl fun d hd => others d (Finset.ne_of_mem_erase hd)] at a
      linarith
    · exact others c e
  have g := big (by omega : 4 ≤ n + 4) _ (among_left (Fin.castLEEmb (Nat.le_add_right n 4)) hx) (Fin.castLEEmb (Nat.le_add_right n 4) c)
  rwa [T.keep 4 _ _ rfl _ hx, Needed.shares_among] at g

end Paper50.InMarks

open Paper50.InMarks in
#print axioms exact_shares
