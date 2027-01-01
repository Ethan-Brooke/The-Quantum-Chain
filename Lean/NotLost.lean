/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import SameShare

/-!
**A quantity that is not lost.** To every list of moments of a strip a number is assigned. It vanishes without moments, a step does not change it, and a balanced beam splitter of two strips changes its total by a fixed factor (`NotLost`). Every such quantity is a multiple of the square plus a multiple of the number of moments (`two_things`), and every such sum is one (`every_mixture`). If one more cycle does not change it, only the square is left (`one_more_round`).

If the system is found equally often at strips with the same share of such a quantity, this is Born's rule for the strip at which it is found (`same_amount_iff_born`).
-/

open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.Pairs
open Minimal.Stages.Own.Two.Often
open Complex
open Simple (turn val)

/-- the opposite of a moment: two steps -/
def opp (p : Bool × Bool) : Bool × Bool := turn (turn p)

theorem comesTo_cons (p : Bool × Bool) (l : List (Bool × Bool)) : comesTo (p :: l) = val p + comesTo l := by
  simp [comesTo]

/-- the sum of the moments, from the number of moments of each of the four kinds -/
theorem comes_by_counts (l : List (Bool × Bool)) :
    comesTo l = ((l.count (true, true) : ℂ) - l.count (false, false)) * (1 + I)
      + ((l.count (true, false) : ℂ) - l.count (false, true)) * (1 - I) := by
  induction l with
  | nil => simp [comesTo]
  | cons p l ih =>
    rw [comesTo_cons, ih]
    obtain ⟨a, b⟩ := p
    cases a <;> cases b <;> simp [val] <;> ring

/-- the square of the sum, from the differences between the numbers of opposite moments -/
theorem born_reads_the_oriented (l : List (Bool × Bool)) :
    normSq (comesTo l) = 2 * (((l.count (true, true) : ℝ) - l.count (false, false)) ^ 2
      + ((l.count (true, false) : ℝ) - l.count (false, true)) ^ 2) := by
  rw [comes_by_counts]
  have e : ((l.count (true, true) : ℂ) - l.count (false, false)) * (1 + I)
        + ((l.count (true, false) : ℂ) - l.count (false, true)) * (1 - I)
      = (((l.count (true, true) : ℝ) - l.count (false, false)
            + ((l.count (true, false) : ℝ) - l.count (false, true)) : ℝ) : ℂ)
        + (((l.count (true, true) : ℝ) - l.count (false, false)
            - ((l.count (true, false) : ℝ) - l.count (false, true)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, normSq_add_mul_I]
  ring

end Minimal.Stages.Own.Two.Traces.Pairs

namespace Minimal.Stages.Own.Two.Traces.Amount
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Traces.Pairs
open Complex
open Simple (turn val)

abbrev Strip := List (Bool × Bool)

/-- a quantity that depends on the sum of the moments alone, vanishes without moments, is not changed by a step, and whose total at two strips a balanced beam splitter changes by a fixed factor -/
structure Kept (W : Strip → ℝ) : Prop where
  empty : W [] = 0
  noCount : ∀ l r : Strip, comesTo l = comesTo r → W l = W r
  step : ∀ l : Strip, W (l.map turn) = W l
  split : ∃ k : ℝ, ∀ l r : Strip, W (l ++ r.map turn) + W (r ++ l.map turn) = k * (W l + W r)

theorem comesTo_map_turn (l : Strip) : comesTo (l.map turn) = I * comesTo l := by
  induction l with
  | nil => simp [comesTo]
  | cons p l ih => rw [List.map_cons, comesTo_cons, comesTo_cons, ih, Simple.val_turn, mul_add]

/-- **The square is such a quantity.** -/
theorem the_square_is_kept : Kept fun l : Strip => normSq (comesTo l) where
  empty := by simp [comesTo]
  noCount := fun l r h => by simp only [h]
  step := fun l => by simp only [comesTo_map_turn, normSq_mul, normSq_I, one_mul]
  split := ⟨2, fun l r => by
    rw [comesTo_two, comesTo_two, comesTo_map_turn, comesTo_map_turn]
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im]
    ring⟩

/-- **A quantity that is not lost:** it vanishes without moments, is not changed by a step, and a balanced beam splitter changes its total at two strips by a fixed factor. It may depend on the whole list of moments -/
structure NotLost (W : Strip → ℝ) : Prop where
  empty : W [] = 0
  step : ∀ l : Strip, W (l.map turn) = W l
  split : ∃ k : ℝ, ∀ l r : Strip, W (l ++ r.map turn) + W (r ++ l.map turn) = k * (W l + W r)

theorem Kept.notLost {W : Strip → ℝ} (K : Kept W) : NotLost W := ⟨K.empty, K.step, K.split⟩

/-- the opposite of every moment of a strip -/
def opps (l : Strip) : Strip := (l.map turn).map turn

theorem opps_opps (l : Strip) : opps (opps l) = l := by
  have t : ∀ p, turn (turn (turn (turn p))) = p := by decide
  simp [opps, Function.comp_def, t]

/-- the factor is two, unless the quantity vanishes everywhere -/
theorem NotLost.two {W : Strip → ℝ} (K : NotLost W) (l r : Strip) :
    W (l ++ r.map turn) + W (r ++ l.map turn) = 2 * (W l + W r) := by
  obtain ⟨k, hk⟩ := K.split
  by_cases h0 : ∀ q, W q = 0
  · simp [h0]
  · rw [not_forall] at h0
    obtain ⟨q, hq⟩ := h0
    have a := hk q []
    simp only [List.map_nil, List.append_nil, List.nil_append, K.empty, K.step, add_zero] at a
    have : (k - 2) * W q = 0 := by linear_combination -a
    rcases mul_eq_zero.1 this with h | h
    · rw [hk, show k = 2 by linarith]
    · exact absurd h hq

/-- the parallelogram law, with the order of the moments kept -/
theorem NotLost.par {W : Strip → ℝ} (K : NotLost W) (x y : Strip) :
    W (x ++ y) + W (opps y ++ x) = 2 * (W x + W y) := by
  have h := K.two x (y.map turn |>.map turn |>.map turn)
  have t : ∀ p, turn (turn (turn (turn p))) = p := by decide
  have e1 : (((y.map turn).map turn).map turn).map turn = y := by simp [Function.comp_def, t]
  have e2 : ((y.map turn).map turn).map turn ++ x.map turn = (opps y ++ x).map turn := by simp [opps]
  rw [e1, e2, K.step, K.step, K.step, K.step] at h
  exact h

/-- three lists in a row: only pairs count -/
theorem NotLost.three {W : Strip → ℝ} (K : NotLost W) (x y z : Strip) :
    W (x ++ y ++ z) = W (x ++ y) + W (y ++ z) + W (x ++ z) - W x - W y - W z := by
  have a := K.par (x ++ y) z
  have b := K.par x (y ++ z)
  have c := K.par (opps z ++ x) y
  have d := K.par x z
  have e : opps (y ++ z) = opps y ++ opps z := by simp [opps]
  rw [e] at b
  simp only [List.append_assoc] at a b c d ⊢
  linarith

/-- a quantity that vanishes for one moment and for two equal ones vanishes everywhere -/
theorem NotLost.nothing {G : Strip → ℝ} (K : NotLost G) (one : G [(true, true)] = 0)
    (pair : G [(true, true), (true, true)] = 0) : ∀ l, G l = 0 := by
  have s1 : ∀ p, G [turn p] = G [p] := fun p => K.step [p]
  have s2 : ∀ p q, G [turn p, turn q] = G [p, q] := fun p q => K.step [p, q]
  have ones : ∀ p, G [p] = 0 := by
    have a := s1 (true, true)
    have b := s1 (turn (true, true))
    have c := s1 (turn (turn (true, true)))
    simp only [turn, Bool.not_true, Bool.not_false] at a b c
    rintro ⟨_ | _, _ | _⟩ <;> linarith
  have P : ∀ p q, G [p, q] + G [opp q, p] = 0 := by
    intro p q
    have h := K.par [p] [q]
    simp only [opps, List.map_cons, List.map_nil, List.cons_append, List.nil_append, ones] at h
    simpa [opp] using h
  -- a pair depends only on the angle between the two
  have pairs : ∀ p q, G [p, q] = 0 := by
    have z0 : ∀ p, G [p, p] = 0 := by
      have a := s2 (true, true) (true, true)
      have b := s2 (turn (true, true)) (turn (true, true))
      have c := s2 (turn (turn (true, true))) (turn (turn (true, true)))
      simp only [turn, Bool.not_true, Bool.not_false] at a b c
      rintro ⟨_ | _, _ | _⟩ <;> linarith
    have z2 : ∀ p, G [opp p, p] = 0 := fun p => by have := P p p; rw [z0] at this; linarith
    have oo : ∀ p, opp (opp p) = p := by decide
    have t4 : ∀ p, turn (opp (turn p)) = p := by decide
    have z1 : ∀ p, G [p, turn p] = 0 := fun p => by
      have a := P p (turn p)
      have b := s2 (opp (turn p)) p
      rw [t4] at b
      linarith
    have z3 : ∀ p, G [turn p, p] = 0 := fun p => by
      have a := P (turn p) p
      have b := s2 (turn p) p
      rw [show turn (turn p) = opp p from rfl] at b
      linarith
    have cover : ∀ p q : Bool × Bool, q = p ∨ q = turn p ∨ p = turn q ∨ p = opp q := by decide
    intro p q
    rcases cover p q with rfl | rfl | rfl | rfl
    · exact z0 _
    · exact z1 _
    · exact z3 _
    · exact z2 _
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l, h with
    | [], _ => exact K.empty
    | [p], _ => exact ones p
    | [p, q], _ => exact pairs p q
    | p :: q :: r :: l, h =>
      have t := K.three [p] [q] (r :: l)
      simp only [List.cons_append, List.nil_append, List.length_cons] at t h
      rw [t, pairs, ones, ones, ih _ (by simp; omega) (q :: r :: l) rfl, ih _ (by simp; omega) (p :: r :: l) rfl,
        ih _ (by simp; omega) (r :: l) rfl]
      ring

/-- every sum of a multiple of the square and a multiple of the number of moments is such a quantity -/
theorem every_mixture (a b : ℝ) : NotLost fun l : Strip => a * normSq (comesTo l) + b * l.length where
  empty := by simp [comesTo]
  step := fun l => by simp only [the_square_is_kept.step, List.length_map]
  split := ⟨2, fun l r => by
    have h := the_square_is_kept.notLost.two l r
    simp only [List.length_append, List.length_map, Nat.cast_add] at h ⊢
    linear_combination a * h⟩

theorem square_one : normSq (comesTo [(true, true)]) = 2 := by
  rw [born_reads_the_oriented]; simp

theorem square_two : normSq (comesTo [(true, true), (true, true)]) = 8 := by
  rw [born_reads_the_oriented]; simp; norm_num

/-- **A quantity that is not lost is a multiple of the square plus a multiple of the number of moments.** -/
theorem two_things {W : Strip → ℝ} (K : NotLost W) :
    ∃ a b : ℝ, ∀ l, W l = a * normSq (comesTo l) + b * l.length := by
  refine ⟨(W [(true, true), (true, true)] - 2 * W [(true, true)]) / 4,
    2 * W [(true, true)] - W [(true, true), (true, true)] / 2, fun l => ?_⟩
  set a := (W [(true, true), (true, true)] - 2 * W [(true, true)]) / 4 with ha
  set b := 2 * W [(true, true)] - W [(true, true), (true, true)] / 2 with hb
  have M := every_mixture a b
  have G : NotLost fun l => W l - (a * normSq (comesTo l) + b * l.length) :=
    { empty := by simpa [K.empty] using M.empty
      step := fun l => by have h := M.step l; rw [K.step]; exact congrArg (W l - ·) h
      split := ⟨2, fun l r => by
        have h := M.two l r
        linear_combination K.two l r - h⟩ }
  have := G.nothing (by simp only [square_one, List.length_singleton, ha, hb]; push_cast; ring)
    (by simp only [square_two, List.length_cons, List.length_nil, ha, hb]; push_cast; ring) l
  linarith

/-- **If one more cycle at a single strip does not change it, it is a multiple of the square.** -/
theorem one_more_round {W : Strip → ℝ} (K : NotLost W) (l₀ : Strip) (h : W (l₀ ++ cycle) = W l₀) (l : Strip) :
    W l = W [(true, true)] / 2 * normSq (comesTo l) := by
  obtain ⟨a, b, e⟩ := two_things K
  rw [e, e, comesTo_two, comesTo_cycle, add_zero, List.length_append, show cycle.length = 4 from rfl] at h
  push_cast at h
  have b0 : b = 0 := by linarith
  rw [e l, e [(true, true)], square_one, b0]
  ring

/-- the first property of `Kept` can therefore be replaced by one on cycles -/
theorem kept_iff {W : Strip → ℝ} : Kept W ↔ (NotLost W ∧ ∀ l, W (l ++ cycle) = W l) :=
  ⟨fun K => ⟨K.notLost, fun l => K.noCount _ _ (by rw [comesTo_two, comesTo_cycle, add_zero])⟩,
   fun ⟨K, h⟩ => ⟨K.empty, fun l r e => by rw [one_more_round K [] (h []) l, one_more_round K [] (h []) r, e], K.step, K.split⟩⟩

/-- the share of a quantity at a strip -/
noncomputable def shareOf (A : Strip → ℝ) {n : ℕ} (x : Runs n) (c : Fin n) : ℝ := A (x c) / ∑ i, A (x i)

/-- two strips with the same share of the quantity are found equally often -/
def SameAmount (A : Strip → ℝ) (W : Often.World) : Prop :=
  ∀ {n m : ℕ} (x : Runs n) (y : Runs m) (hx : NotAll x) (hy : NotAll y) (c : Fin n) (d : Fin m),
    shareOf A x c = shareOf A y d → AsOften (Often.part (W.found x hx) c) (Often.part (W.found y hy) d)

theorem shareOf_eq {A : Strip → ℝ} (K : NotLost A) (l₀ : Strip) (h : A (l₀ ++ cycle) = A l₀)
    (some : A [(true, true)] ≠ 0) {n : ℕ} (x : Runs n) (c : Fin n) : shareOf A x c = shares x c := by
  have e : ∀ i, A (x i) = A [(true, true)] / 2 * normSq (comesTo (x i)) := fun i => one_more_round K l₀ h (x i)
  unfold shareOf shares
  rw [e c, Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, mul_div_mul_left _ _ (div_ne_zero some two_ne_zero)]

/-- **Equal shares of the quantity, equal frequencies: this is Born's rule for the strip at which a system is found,** if the quantity is not lost and one more cycle does not change it. -/
theorem same_amount_iff_born {A : Strip → ℝ} (K : NotLost A) (l₀ : Strip) (h : A (l₀ ++ cycle) = A l₀)
    (some : A [(true, true)] ≠ 0) {W : Often.World} : SameAmount A W ↔
    ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n),
      Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  rw [← OneForThree.same_share_iff_born]
  have e : ∀ {n : ℕ} (x : Runs n) (c : Fin n), shareOf A x c = shares x c := shareOf_eq K l₀ h some
  exact ⟨fun S _ _ x y hx hy c d t => S x y hx hy c d (by rw [e, e, t]),
    fun S _ _ x y hx hy c d t => S x y hx hy c d (by rw [← e, ← e, t])⟩

end Minimal.Stages.Own.Two.Traces.Amount
