/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.Tactic.IntervalCases

/-!
# If each place is one number, which steps can there be?

A place is some outputs, each marked or not. Places follow one another by a step, of whatever kind: no loop is asked for, no twist, and no start is named. Suppose that the place after `d` steps has the number `c ^ d * v`, and that the number of outputs that two places have alike is a constant plus the real part of the product of their numbers.

* If the place ever changes, then `c` is `-1`, a cube root of one, or `i` or `-i` (`steps_there_can_be`).
* If some place is the first with every output turned over, as one twist makes it, then `c` is `-1`, `i` or `-i` (`a_quarter_or_a_half`).
* If `c` is `i` or `-i`, every output is turned over by two steps, half of them by the one step and half by the next (`it_is_the_ring`). So the drawing is the ring of two memories, written out some number of times.

This is the reason for the quarter cycle of the elementary unit.
-/

set_option autoImplicit false

namespace Minimal.OneNumber

open Complex

variable {ι : Type} [Fintype ι]

/-- how many outputs two places have alike -/
def alike (x y : ι → Bool) : ℕ := (Finset.univ.filter fun i => x i = y i).card

theorem alike_self (x : ι → Bool) : alike x x = Fintype.card ι := by simp [alike]

/-- an output as a number, one or nought -/
def num (b : Bool) : ℝ := if b then 1 else 0

/-- the outputs unlike are a sum of squares -/
theorem unlike (x y : ι → Bool) : ∑ i, (num (x i) - num (y i)) ^ 2 = (Fintype.card ι : ℝ) - alike x y := by
  have e : ∀ i, (num (x i) - num (y i)) ^ 2 = 1 - if x i = y i then (1 : ℝ) else 0 := fun i => by
    cases x i <;> cases y i <;> simp [num]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, alike, Finset.sum_boole]

/-- **each place is one number:** the place after `d` steps has the number `c ^ d * v`, and the outputs alike are a constant and the real part of a product -/
def Single (P : ℕ → ι → Bool) (z : ℝ) (v c : ℂ) : Prop := ∀ d e, (alike (P d) (P e) : ℝ) = z + (star (c ^ d * v) * (c ^ e * v)).re

variable {P : ℕ → ι → Bool} {z : ℝ} {v c : ℂ}

theorem size (h : Single P z v c) (d : ℕ) : (Fintype.card ι : ℝ) = z + normSq c ^ d * normSq v := by
  have := h d d
  rw [alike_self, show star (c ^ d * v) * (c ^ d * v) = ((normSq c ^ d * normSq v : ℝ) : ℂ) by rw [← map_pow, ← normSq_mul, normSq_eq_conj_mul_self]; rfl, ofReal_re] at this
  exact this

/-- if the place ever changes, its number isn't nothing, and a step keeps its size -/
theorem unit (h : Single P z v c) (moves : ∃ d, P d ≠ P 0) : 0 < normSq v ∧ normSq c = 1 := by
  have a := size h 0; have b := size h 1; rw [pow_zero, one_mul] at a; rw [pow_one] at b
  have s0 : normSq v ≠ 0 := fun e => by
    obtain ⟨d, hd⟩ := moves
    have t := h d 0
    rw [normSq_eq_zero.1 e] at t; simp only [mul_zero, zero_re, add_zero] at t
    rw [e, add_zero] at a
    have u := unlike (P d) (P 0)
    rw [t, a, sub_self] at u
    refine hd (funext fun i => ?_)
    have w := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 u i (Finset.mem_univ i)
    revert w; cases P d i <;> cases P 0 i <;> simp [num]
  refine ⟨lt_of_le_of_ne (normSq_nonneg v) (Ne.symm s0), ?_⟩
  have : (normSq c - 1) * normSq v = 0 := by linarith
  rcases mul_eq_zero.1 this with e | e
  exacts [by linarith, absurd e s0]

/-- the outputs unlike, by how many steps lie between -/
theorem apart (h : Single P z v c) (c1 : normSq c = 1) (d k : ℕ) : ∑ i, (num (P d i) - num (P (d + k) i)) ^ 2 = normSq v * (1 - (c ^ k).re) := by
  rw [unlike, h, size h 0, pow_zero, one_mul, show star (c ^ d * v) * (c ^ (d + k) * v) = ((normSq c ^ d * normSq v : ℝ) : ℂ) * c ^ k by
    rw [← map_pow, ← normSq_mul, normSq_eq_conj_mul_self, pow_add]; show (starRingEnd ℂ) _ * _ = _; ring, re_ofReal_mul, c1, one_pow, one_mul]
  ring

theorem powers (c1 : normSq c = 1) : (c ^ 2).re = 2 * c.re ^ 2 - 1 ∧ (c ^ 3).re = 4 * c.re ^ 3 - 3 * c.re := by
  rw [normSq_apply] at c1
  have q : c.im * c.im = 1 - c.re * c.re := by linarith
  constructor
  · simp only [pow_two, mul_re]; linarith
  · simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]; linear_combination (-3 * c.re) * q

/-- **four places in a row:** at every output the same rule joins them -/
theorem four (h : Single P z v c) (c1 : normSq c = 1) (i : ι) (d : ℕ) :
    num (P (d + 3) i) - (1 + 2 * c.re) * num (P (d + 2) i) + (1 + 2 * c.re) * num (P (d + 1) i) - num (P d i) = 0 := by
  set s := 1 + 2 * c.re with hs
  obtain ⟨p2, p3⟩ := powers c1
  have e : ∀ j, (num (P (d + 3) j) - s * num (P (d + 2) j) + s * num (P (d + 1) j) - num (P d j)) ^ 2 =
      s * (num (P d j) - num (P (d + 1) j)) ^ 2 + s ^ 2 * (num (P (d + 1) j) - num (P (d + 1 + 1) j)) ^ 2 + s * (num (P (d + 2) j) - num (P (d + 2 + 1) j)) ^ 2
      - s * (num (P d j) - num (P (d + 2) j)) ^ 2 - s * (num (P (d + 1) j) - num (P (d + 1 + 2) j)) ^ 2 + (num (P d j) - num (P (d + 3) j)) ^ 2 := fun j => by
    show _ = s * (num (P d j) - num (P (d + 1) j)) ^ 2 + s ^ 2 * (num (P (d + 1) j) - num (P (d + 2) j)) ^ 2 + s * (num (P (d + 2) j) - num (P (d + 3) j)) ^ 2
      - s * (num (P d j) - num (P (d + 2) j)) ^ 2 - s * (num (P (d + 1) j) - num (P (d + 3) j)) ^ 2 + (num (P d j) - num (P (d + 3) j)) ^ 2
    ring
  have t : ∑ j, (num (P (d + 3) j) - s * num (P (d + 2) j) + s * num (P (d + 1) j) - num (P d j)) ^ 2 = 0 := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, apart h c1, p2, p3, pow_one]
    rw [hs]; ring
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 t i (Finset.mem_univ i))

/-- two places one step apart are not the same -/
theorem changes (h : Single P z v c) (moves : ∃ d, P d ≠ P 0) (d : ℕ) : ∃ i, P d i ≠ P (d + 1) i := by
  obtain ⟨s0, c1⟩ := unit h moves
  by_contra q; push Not at q
  have r1 : c.re = 1 := by
    have := apart h c1 d 1
    rw [Finset.sum_eq_zero (fun i _ => by rw [q i, sub_self]; ring), pow_one] at this
    rcases mul_eq_zero.1 this.symm with e | e
    exacts [absurd e s0.ne', by linarith]
  have im0 : c.im = 0 := by rw [normSq_apply, r1] at c1; nlinarith
  have one : c = 1 := Complex.ext r1 im0
  obtain ⟨k, hk⟩ := moves
  refine hk (funext fun i => ?_)
  have := apart h c1 0 k
  rw [one, one_pow, one_re, sub_self, mul_zero, zero_add] at this
  have w := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 this i (Finset.mem_univ i)
  revert w; cases P k i <;> cases P 0 i <;> simp [num]

/-- **The theorem.** Every output is a yes or a no, and each place is one number. If the place ever changes, a step is `-1`, a cube root of one, or `i` or `-i` -/
theorem steps_there_can_be (h : Single P z v c) (moves : ∃ d, P d ≠ P 0) : c = -1 ∨ c ^ 2 + c + 1 = 0 ∨ c = I ∨ c = -I := by
  obtain ⟨-, c1⟩ := unit h moves
  obtain ⟨i, hi⟩ := changes h moves 1
  have f := four h c1 i 0
  simp only [zero_add] at f
  have r : c.re = -1 ∨ c.re = -1 / 2 ∨ c.re = 0 := by
    revert f hi
    show P 1 i ≠ P 2 i → _
    cases P 0 i <;> cases P 1 i <;> cases P 2 i <;> cases P 3 i <;> intro hi f <;> simp only [num, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, if_true, if_false, Bool.false_eq_true] at hi f <;>
      first
        | (left; linarith)
        | (right; left; linarith)
        | (right; right; linarith)
  have q : c.re * c.re + c.im * c.im = 1 := by rw [normSq_apply] at c1; exact c1
  rcases r with r | r | r
  · left; exact Complex.ext (by simp [r]) (by rw [r] at q; simp; nlinarith)
  · right; left
    rw [r] at q
    refine Complex.ext ?_ ?_
    · simp only [pow_two, add_re, mul_re, one_re, zero_re, r]; linarith
    · simp only [pow_two, add_im, mul_im, one_im, zero_im, r]; ring
  · right; right
    rw [r] at q
    have : (c.im - 1) * (c.im + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · left; exact Complex.ext (by simp [r]) (by simp; linarith)
    · right; exact Complex.ext (by simp [r]) (by simp; linarith)

/-- **If one place is another with every output turned over,** as one twist makes it, a step is `-1`, or it is a quarter turn, one way or the other -/
theorem a_quarter_or_a_half [Nonempty ι] (h : Single P z v c) {e : ℕ} (over : ∀ i, P e i = !P 0 i) : c = -1 ∨ c = I ∨ c = -I := by
  have moves : ∃ d, P d ≠ P 0 := ⟨e, fun q => by have := over (Classical.arbitrary ι); rw [q] at this; cases x : P 0 (Classical.arbitrary ι) <;> simp [x] at this⟩
  rcases steps_there_can_be h moves with r | r | r | r
  · exact .inl r
  · exfalso
    obtain ⟨s0, c1⟩ := unit h moves
    have cube : c ^ 3 = 1 := by linear_combination (c - 1) * r
    have re1 : c.re = -1 / 2 := by
      have a := congrArg re r; simp only [pow_two, add_re, mul_re, one_re, zero_re] at a
      rw [normSq_apply] at c1
      have : (2 * c.re + 1) * c.re = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e
      · linarith
      · have b := congrArg im r; simp only [pow_two, add_im, mul_im, one_im, zero_im] at b
        rw [e] at b c1; have : c.im = 0 := by linarith
        rw [this] at c1; norm_num at c1
    have re2 : (c ^ 2).re = -1 / 2 := by rw [(powers c1).1, re1]; norm_num
    have card : (Fintype.card ι : ℝ) = normSq v * (1 - (c ^ e).re) := by
      have := apart h c1 0 e
      rw [zero_add] at this
      rw [← this, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i _ => by rw [over i]; cases P 0 i <;> simp [num]]
      simp
    have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have ce : (c ^ e).re = 1 ∨ (c ^ e).re = -1 / 2 := by
      have := Nat.mod_lt e (show 0 < 3 by norm_num)
      rw [← Nat.div_add_mod e 3, pow_add, pow_mul, cube, one_pow, one_mul]
      interval_cases e % 3
      exacts [.inl (by simp), .inr (by rw [pow_one, re1]), .inr re2]
    have ce : (c ^ e).re = -1 / 2 := ce.resolve_left fun q => by rw [q, sub_self, mul_zero] at card; linarith
    rw [ce] at card
    have full : ∀ d k : ℕ, (c ^ k).re = -1 / 2 → ∀ i, P d i ≠ P (d + k) i := fun d k hk i q => by
      have a := unlike (P d) (P (d + k))
      rw [apart h c1, hk, ← card] at a
      have : alike (P d) (P (d + k)) = 0 := by have : (alike (P d) (P (d + k)) : ℝ) = 0 := by linarith
                                               exact_mod_cast this
      rw [alike, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this (Finset.mem_univ i) q
    let i := Classical.arbitrary ι
    have a := full 0 1 (by rw [pow_one, re1]) i; have b := full 1 1 (by rw [pow_one, re1]) i; have d := full 0 2 re2 i
    simp only [zero_add, Nat.reduceAdd] at a b d
    revert a b d; cases P 0 i <;> cases P 1 i <;> cases P 2 i <;> simp
  · exact .inr (.inl r)
  · exact .inr (.inr r)

/-- **and with a quarter turn it is the ring of two, written out some number of times:** every output is turned over by two steps, and at each step just half of them are -/
theorem it_is_the_ring [Nonempty ι] (h : Single P z v c) {e : ℕ} (over : ∀ i, P e i = !P 0 i) (q : c = I ∨ c = -I) :
    (∀ d i, P (d + 2) i = !P d i) ∧ ∀ d, 2 * alike (P d) (P (d + 1)) = Fintype.card ι := by
  have moves : ∃ d, P d ≠ P 0 := ⟨e, fun q => by have := over (Classical.arbitrary ι); rw [q] at this; cases x : P 0 (Classical.arbitrary ι) <;> simp [x] at this⟩
  obtain ⟨s0, c1⟩ := unit h moves
  have c2 : c ^ 2 = -1 := by rcases q with rfl | rfl <;> simp
  have re0 : c.re = 0 := by rcases q with rfl | rfl <;> simp
  have card : (Fintype.card ι : ℝ) = normSq v * (1 - (c ^ e).re) := by
    have := apart h c1 0 e
    rw [zero_add] at this
    rw [← this, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i _ => by rw [over i]; cases P 0 i <;> simp [num]]
    simp
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have two : ∀ d, ∑ i, (num (P d i) - num (P (d + 2) i)) ^ 2 = normSq v * 2 := fun d => by rw [apart h c1, c2]; simp; ring_nf; simp
  have most : ∀ d, ∑ i, (num (P d i) - num (P (d + 2) i)) ^ 2 ≤ Fintype.card ι := fun d => by rw [unlike]; linarith [Nat.cast_nonneg (α := ℝ) (alike (P d) (P (d + 2)))]
  have ce : (c ^ e).re = 1 ∨ (c ^ e).re = 0 ∨ (c ^ e).re = -1 := by
    have := Nat.mod_lt e (show 0 < 2 by norm_num)
    rw [← Nat.div_add_mod e 2, pow_add, pow_mul, c2]
    rcases neg_one_pow_eq_or ℂ (e / 2) with a | a <;> rw [a] <;> interval_cases e % 2 <;> simp [re0]
  have full : (Fintype.card ι : ℝ) = normSq v * 2 := by
    have m := most 0; rw [two] at m
    rcases ce with r | r | r <;> rw [r] at card
    · linarith
    · linarith
    · linarith
  refine ⟨fun d i => ?_, fun d => ?_⟩
  · have a := unlike (P d) (P (d + 2))
    rw [two, ← full] at a
    have : alike (P d) (P (d + 2)) = 0 := by have : (alike (P d) (P (d + 2)) : ℝ) = 0 := by linarith
                                             exact_mod_cast this
    rw [alike, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    have := this (Finset.mem_univ i)
    revert this; cases P d i <;> cases P (d + 2) i <;> simp
  · have a := unlike (P d) (P (d + 1))
    rw [apart h c1, pow_one, re0, sub_zero, mul_one] at a
    have : (2 * alike (P d) (P (d + 1)) : ℝ) = Fintype.card ι := by linarith
    exact_mod_cast this

/-! ## A loop of memories with one twist, from any start -/

variable {k : ℕ}

/-- one step of a loop of `k + 1` memories with one twist -/
def pass (x : Fin (k + 1) → Bool) : Fin (k + 1) → Bool := Fin.cons (!x (Fin.last k)) fun i : Fin k => x i.castSucc

/-- after `d` steps the last outputs are at the front, turned over -/
theorem pass_is (x : Fin (k + 1) → Bool) : ∀ d ≤ k + 1, ∀ i j : Fin (k + 1), ((i : ℕ) = j + d → pass^[d] x i = x j) ∧ ((i : ℕ) + (k + 1) = j + d → pass^[d] x i = !x j)
  | 0, _, i, j => ⟨fun e => by rw [show i = j from Fin.ext (by simpa using e)]; rfl, fun e => by have := j.isLt; omega⟩
  | d + 1, h, i, j => by
    rw [Function.iterate_succ_apply', pass]
    refine Fin.cases ?_ (fun a => ?_) i
    · refine ⟨fun e => by simp at e, fun e => ?_⟩
      rw [Fin.cons_zero, (pass_is x d (by omega) (Fin.last k) j).1 (by simp at e ⊢; omega)]
    · rw [Fin.cons_succ]
      exact ⟨fun e => (pass_is x d (by omega) a.castSucc j).1 (by simp at e ⊢; omega), fun e => (pass_is x d (by omega) a.castSucc j).2 (by simp at e ⊢; omega)⟩

/-- once round, every output is turned over, from any start -/
theorem once_round (x : Fin (k + 1) → Bool) (i : Fin (k + 1)) : pass^[k + 1] x i = !x i := (pass_is x (k + 1) le_rfl i i).2 rfl

/-- **Any loop with one twist, from any start.** If each of its places is one number, a step is `-1`, `i` or `-i`. If it is `i` or `-i`, every output is turned over by two steps, and there are twice an odd number of memories: the ring of two, written out that odd number of times -/
theorem any_loop (x : Fin (k + 1) → Bool) (h : Single (fun d => pass^[d] x) z v c) :
    (c = -1 ∨ c = I ∨ c = -I) ∧ ((c = I ∨ c = -I) → (∀ d i, pass^[d + 2] x i = !pass^[d] x i) ∧ ∃ m, k + 1 = 2 * (2 * m + 1)) := by
  have over : ∀ i, pass^[k + 1] x i = !pass^[0] x i := once_round x
  refine ⟨a_quarter_or_a_half h over, fun q => ?_⟩
  obtain ⟨a, b⟩ := it_is_the_ring h over q
  refine ⟨a, ?_⟩
  have b0 := b 0; rw [Fintype.card_fin] at b0
  have r : ∀ m i, pass^[2 * m] x i = if m % 2 = 0 then x i else !x i := fun m => by
    induction m with
    | zero => exact fun i => rfl
    | succ m ih =>
      intro i; rw [show 2 * (m + 1) = 2 * m + 2 by ring, a, ih]
      rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e, Nat.add_mod]
  set t := alike (pass^[0] x) (pass^[0 + 1] x) with ht
  have o : ∀ N, N = k + 1 → pass^[N] x 0 = !x 0 := fun N e => by rw [e]; exact once_round x 0
  have o := o _ b0
  rw [r] at o
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · rw [if_pos e] at o; cases x' : x 0 <;> simp [x'] at o
  · exact ⟨t / 2, by omega⟩

/-- **so two is the least, and not the only number:** six memories with one twist, begun from marked, marked, blank, blank, marked, marked, are one number too, and a step is `i` -/
theorem six_will_do : Single (fun d => pass^[d] (![true, true, false, false, true, true] : Fin 6 → Bool)) 3 (Real.sqrt 3 : ℂ) I := by
  have per : ∀ d, pass^[d + 4] (![true, true, false, false, true, true] : Fin 6 → Bool) = pass^[d] ![true, true, false, false, true, true] := fun d => by
    rw [Function.iterate_add_apply]; congr 1; decide
  have red : ∀ d, pass^[d] (![true, true, false, false, true, true] : Fin 6 → Bool) = pass^[d % 4] ![true, true, false, false, true, true] := fun d => by
    conv_lhs => rw [← Nat.mod_add_div d 4]
    generalize d / 4 = q
    induction q with
    | zero => rfl
    | succ q ih => rw [show d % 4 + 4 * (q + 1) = d % 4 + 4 * q + 4 by ring, per, ih]
  have pw : ∀ d : ℕ, I ^ d = I ^ (d % 4) := fun d => by conv_lhs => rw [← Nat.mod_add_div d 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]
  intro d e
  have three : star (I ^ d * (Real.sqrt 3 : ℂ)) * (I ^ e * (Real.sqrt 3 : ℂ)) = ((3 : ℝ) : ℂ) * (star (I ^ d) * I ^ e) := by
    have : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = ((3 : ℝ) : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rw [star_mul, show star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) from conj_ofReal _]; linear_combination (star (I ^ d) * I ^ e) * this
  show (alike (pass^[d] _) (pass^[e] _) : ℝ) = _
  rw [three, re_ofReal_mul, red d, red e, pw d, pw e]
  have hd := Nat.mod_lt d (show 0 < 4 by norm_num); have he := Nat.mod_lt e (show 0 < 4 by norm_num)
  have num' : ∀ a < 4, ∀ b < 4, (alike (pass^[a] (![true, true, false, false, true, true] : Fin 6 → Bool)) (pass^[b] ![true, true, false, false, true, true]) : ℤ) = 3 + 3 * (if a = b then 1 else if (a + 2) % 4 = b then -1 else 0) := by decide
  have im' : ∀ a < 4, ∀ b < 4, (star (I ^ a) * I ^ b).re = (if a = b then 1 else if (a + 2) % 4 = b then -1 else 0 : ℤ) := fun a ha b hb => by
    interval_cases a <;> interval_cases b <;> simp [pow_succ]
  rw [im' _ hd _ he]
  exact_mod_cast num' _ hd _ he

/-- **the cube root is met where there is no twist:** three outputs, one of them marked, handed round -/
theorem a_third_turn : ∃ (P : ℕ → Fin 3 → Bool) (z : ℝ) (v c : ℂ), Single P z v c ∧ c ^ 2 + c + 1 = 0 := by
  let c : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have c0 : c ^ 2 + c + 1 = 0 := by
    refine Complex.ext ?_ ?_
    · simp only [pow_two, add_re, mul_re, one_re, zero_re, c]; linarith
    · simp only [pow_two, add_im, mul_im, one_im, zero_im, c]; ring
  have c3 : c ^ 3 = 1 := by linear_combination (c - 1) * c0
  have pw : ∀ d : ℕ, c ^ d = c ^ (d % 3) := fun d => by conv_lhs => rw [← Nat.mod_add_div d 3, pow_add, pow_mul, c3, one_pow, mul_one]
  refine ⟨fun d i => decide (d % 3 = (i : ℕ)), 5 / 3, (Real.sqrt (4 / 3) : ℂ), c, fun d e => ?_, c0⟩
  have k : star (c ^ d * (Real.sqrt (4 / 3) : ℂ)) * (c ^ e * (Real.sqrt (4 / 3) : ℂ)) = ((4 / 3 : ℝ) : ℂ) * (star (c ^ d) * c ^ e) := by
    have : (Real.sqrt (4 / 3) : ℂ) * (Real.sqrt (4 / 3) : ℂ) = ((4 / 3 : ℝ) : ℂ) := by rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rw [star_mul, show star (Real.sqrt (4 / 3) : ℂ) = (Real.sqrt (4 / 3) : ℂ) from conj_ofReal _]; linear_combination (star (c ^ d) * c ^ e) * this
  show (alike (fun i : Fin 3 => decide (d % 3 = (i : ℕ))) (fun i : Fin 3 => decide (e % 3 = (i : ℕ))) : ℝ) = _
  rw [k, re_ofReal_mul, pw d, pw e]
  have hd := Nat.mod_lt d (show 0 < 3 by norm_num); have he := Nat.mod_lt e (show 0 < 3 by norm_num)
  generalize d % 3 = a at *; generalize e % 3 = b at *
  have n : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → (alike (fun i : Fin 3 => decide (a = (i : ℕ))) (fun i : Fin 3 => decide (b = (i : ℕ))) : ℕ) = if a = b then 3 else 1 := by decide
  have c2 : c ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [show c ^ 2 = -c - 1 by linear_combination c0]; refine Complex.ext ?_ ?_ <;> simp [c]; norm_num
  have m : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → (star (c ^ a) * c ^ b).re = if a = b then 1 else -1 / 2 := fun a ha b hb => by
    interval_cases a <;> interval_cases b <;> simp only [pow_zero, pow_one, c2] <;> simp [c] <;> nlinarith
  rw [n a hd b he, m a hd b he]
  split_ifs <;> norm_num

end Minimal.OneNumber
#print axioms Minimal.OneNumber.steps_there_can_be
#print axioms Minimal.OneNumber.a_quarter_or_a_half
#print axioms Minimal.OneNumber.it_is_the_ring
#print axioms Minimal.OneNumber.any_loop
#print axioms Minimal.OneNumber.six_will_do
#print axioms Minimal.OneNumber.a_third_turn
