/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_turn_round_resolution
title: In a region of n distinctions one rearrangement carries the relation of a record with its start through every count value and back, one opposition at a step; every real value is reached to one part in n
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_TurnRound and Def_APFPaper5_K1_AlignmentCount. The relation
 sentence adopted by the author on 2026-11-13 10:46 HST and the continuity clause adopted on 2026-11-12 are the
 statements these theorems are a count-model form of; neither is consumed. Paper 5 Supplement
 v7.33:3559-3564 and 3670-3674 (finite-resolution orbit cover; exact circle closure needs infinite order).
 FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: none. Every statement is about a supplied map on the records of a region.
statement: with n = m + 1 distinctions and a record held on one side throughout as the start:
 (turnRound_iterate_uniform) after k steps, k at most n, the last k distinctions are on the other side;
 (turnRound_carries_out) the overlap of the record with its start is then n - 2k;
 (turnRound_half_way) after n steps every distinction is on the other side;
 (turnRound_carries_back) after n + k steps the overlap is 2k - n;
 (turnRound_returns_uniform) after 2n steps the record is back;
 (turnRound_each_step_one_away) each step along the way moves the record exactly one opposition;
 (turnRound_two_steps_not_back) with at least two distinctions, two steps are never back;
 (turnRound_keeps_overlap) the map keeps the overlap of every two records;
 (turnRound_to_resolution) every real t between -1 and 1 is no further than 1/n from overlap/n at some step;
 (turnRound_every_resolution) so for every resolution some region reaches t that closely;
 (turnRound_twice_as_far_is_linear) twice as many steps take overlap/n from c to 2c - 1;
 (turnRound_meets_double_turn_rule_iff) that equals 2c^2 - 1, the rule for a turn taken twice in the
 two-component model, exactly when there is no turn or the turn is the quarter turn.
reading: the count model has "through its whole range and back, and the way back retraces the way out" at
 every finite resolution, with the relation linear in the number of steps. It has no continuum in any one
 region. The count relation and the relation of the two-component model agree on a turn taken twice only at
 the quarter turn, which is why the quarter turn is exact in counts and nothing finer is.
not_claimed: that this map is an admitted hold; that a region with many distinctions exists at an interface;
 that the relation is continuous; the circle law. The map moves a general record more than one opposition, so
 it does not meet sentence IV as typed for every record (Thm_APFPaper5_K1_moves_iff_quarter_turn) unless
 n = 2.
-/
import Definitions.Def_APFPaper5_K1_TurnRound
import Theorems.Thm_APFPaper5_K1_keeps_relations_iff_rearranged
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace APFPaper5.K1

theorem turnRound_last (m : ℕ) (v : Fin (m + 1) → Bool) :
    turnRound m v ⟨m, Nat.lt_succ_self m⟩ = !(v ⟨0, Nat.succ_pos m⟩) := by
  show xor (decide (m = m)) (v (finRotate (m + 1) ⟨m, _⟩)) = _
  have hd : decide (m = m) = true := decide_eq_true rfl
  rw [finRotate_last', hd, Bool.true_xor]

theorem turnRound_of_lt (m : ℕ) (v : Fin (m + 1) → Bool) (k : ℕ) (h : k < m) :
    turnRound m v ⟨k, Nat.lt_succ_of_lt h⟩ = v ⟨k + 1, Nat.succ_lt_succ h⟩ := by
  show xor (decide (k = m)) (v (finRotate (m + 1) ⟨k, _⟩)) = _
  have hd : decide (k = m) = false := decide_eq_false (Nat.ne_of_lt h)
  rw [finRotate_of_lt h, hd, Bool.false_xor]

theorem turnRound_iterate_uniform (m : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ m + 1) (i : ℕ)
    (hi : i < m + 1) :
    (turnRound m)^[k] (fun _ => b) ⟨i, hi⟩ = xor b (decide (m + 1 ≤ i + k)) := by
  induction k generalizing i with
  | zero =>
    have hd : decide (m + 1 ≤ i + 0) = false := decide_eq_false (by omega)
    rw [hd, Bool.xor_false]
    rfl
  | succ k ih =>
    have hk' : k ≤ m + 1 := by omega
    rw [Function.iterate_succ_apply']
    by_cases hj : i = m
    · subst hj
      rw [turnRound_last, ih hk' 0 (Nat.succ_pos _)]
      have h1 : decide (i + 1 ≤ 0 + k) = false := decide_eq_false (by omega)
      have h2 : decide (i + 1 ≤ i + (k + 1)) = true := decide_eq_true (by omega)
      rw [h1, h2]
      cases b <;> rfl
    · have hlt : i < m := by omega
      rw [turnRound_of_lt m _ i hlt, ih hk' (i + 1) (Nat.succ_lt_succ hlt)]
      have e : i + 1 + k = i + (k + 1) := by omega
      rw [e]

theorem turnRound_iterate_uniform_next (m : ℕ) (b : Bool) (k : ℕ) (hk : k < m + 1) :
    (turnRound m)^[k + 1] (fun _ => b)
      = Function.update ((turnRound m)^[k] (fun _ => b)) ⟨m - k, by omega⟩ (!b) := by
  funext j
  obtain ⟨i, hi⟩ := j
  rw [turnRound_iterate_uniform m b (k + 1) (by omega) i hi]
  by_cases h : i = m - k
  · subst h
    have hd : decide (m + 1 ≤ m - k + (k + 1)) = true := decide_eq_true (by omega)
    rw [Function.update_self, hd, Bool.xor_true]
  · have hne : (⟨i, hi⟩ : Fin (m + 1)) ≠ ⟨m - k, by omega⟩ := fun e => h (congrArg Fin.val e)
    rw [Function.update_of_ne hne, turnRound_iterate_uniform m b k (by omega) i hi]
    have hd : decide (m + 1 ≤ i + (k + 1)) = decide (m + 1 ≤ i + k) :=
      decide_eq_decide.mpr (by constructor <;> intro _ <;> omega)
    rw [hd]

theorem overlap_uniform_threshold (m : ℕ) (b c : Bool) (k : ℕ) (hk : k ≤ m + 1) :
    overlapOn Finset.univ (fun _ : Fin (m + 1) => b) ((turnRound m)^[k] (fun _ => c))
      = side b * side c * ((m : ℝ) + 1 - 2 * (k : ℝ)) := by
  induction k with
  | zero =>
    show overlapOn Finset.univ (fun _ : Fin (m + 1) => b) (fun _ => c) = _
    unfold overlapOn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  | succ k ih =>
    have hk' : k < m + 1 := by omega
    rw [turnRound_iterate_uniform_next m c k hk', overlap_update, ih (by omega),
      turnRound_iterate_uniform m c k (by omega) (m - k) (by omega)]
    have hd : decide (m + 1 ≤ m - k + k) = false := decide_eq_false (by omega)
    rw [hd, Bool.xor_false, side_not]
    push_cast
    ring

theorem turnRound_carries_out (m : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ m + 1) :
    overlapOn Finset.univ (fun _ : Fin (m + 1) => b) ((turnRound m)^[k] (fun _ => b))
      = (m : ℝ) + 1 - 2 * (k : ℝ) := by
  rw [overlap_uniform_threshold m b b k hk, side_mul_self, one_mul]

theorem turnRound_half_way (m : ℕ) (b : Bool) :
    (turnRound m)^[m + 1] (fun _ => b) = fun _ => !b := by
  funext j
  obtain ⟨i, hi⟩ := j
  have hd : decide (m + 1 ≤ i + (m + 1)) = true := decide_eq_true (by omega)
  rw [turnRound_iterate_uniform m b (m + 1) le_rfl i hi, hd, Bool.xor_true]

theorem turnRound_carries_back (m : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ m + 1) :
    overlapOn Finset.univ (fun _ : Fin (m + 1) => b) ((turnRound m)^[k + (m + 1)] (fun _ => b))
      = 2 * (k : ℝ) - ((m : ℝ) + 1) := by
  rw [Function.iterate_add_apply, turnRound_half_way, overlap_uniform_threshold m b (!b) k hk,
    side_not]
  have e : side b * -side b = -1 := by rw [mul_neg, side_mul_self]
  rw [e]
  ring

theorem turnRound_returns_uniform (m : ℕ) (b : Bool) :
    (turnRound m)^[(m + 1) + (m + 1)] (fun _ => b) = fun _ => b := by
  rw [Function.iterate_add_apply, turnRound_half_way, turnRound_half_way, Bool.not_not]

theorem turnRound_keeps_overlap (m : ℕ) (x y : Fin (m + 1) → Bool) :
    overlapOn Finset.univ (turnRound m x) (turnRound m y) = overlapOn Finset.univ x y :=
  holdStep_keeps_overlap _ _ x y

theorem turnRound_iterate_keeps_overlap (m k : ℕ) (x y : Fin (m + 1) → Bool) :
    overlapOn Finset.univ ((turnRound m)^[k] x) ((turnRound m)^[k] y)
      = overlapOn Finset.univ x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', turnRound_keeps_overlap, ih]

theorem turnRound_each_step_one_away (m : ℕ) (b : Bool) (k : ℕ) :
    overlapOn Finset.univ ((turnRound m)^[k] (fun _ => b)) ((turnRound m)^[k + 1] (fun _ => b))
      = ((Finset.univ : Finset (Fin (m + 1))).card : ℝ) - 2 := by
  rw [Function.iterate_add_apply, turnRound_iterate_keeps_overlap,
    turnRound_carries_out m b 1 (by omega), Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

theorem turnRound_two_steps_not_back (m : ℕ) (hm : 1 ≤ m) (b : Bool) (k : ℕ) :
    (turnRound m)^[k + 2] (fun _ => b) ≠ (turnRound m)^[k] (fun _ => b) := by
  intro e
  have h1 : overlapOn Finset.univ ((turnRound m)^[k] (fun _ => b))
      ((turnRound m)^[k + 2] (fun _ => b)) = (m : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ) := by
    rw [Function.iterate_add_apply, turnRound_iterate_keeps_overlap,
      turnRound_carries_out m b 2 (by omega)]
  rw [e, turnRound_iterate_keeps_overlap, overlap_of_same_alignment, Finset.card_univ,
    Fintype.card_fin] at h1
  push_cast at h1
  linarith

theorem turnRound_to_resolution (m : ℕ) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    ∃ k : ℕ, k ≤ m + 1 ∧
      |overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
          ((turnRound m)^[k] (fun _ => false)) / ((m : ℝ) + 1) - t| ≤ 1 / ((m : ℝ) + 1) := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - t) * ((m : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : 0 ≤ (1 - t) * ((m : ℝ) + 1) := mul_nonneg (by linarith) hN.le
    linarith
  have hxN : x ≤ (m : ℝ) + 1 := by
    rw [hx]
    have : (1 - t) * ((m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hN.le
    linarith
  have hk1 : ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : x + 1 / 2 < ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : ⌊x + 1 / 2⌋₊ ≤ m + 1 := by
    have h : ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have := Nat.cast_lt.mp h
    omega
  refine ⟨⌊x + 1 / 2⌋₊, hkN, ?_⟩
  rw [turnRound_carries_out m false _ hkN]
  have e : ((m : ℝ) + 1 - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)) / ((m : ℝ) + 1) - t
      = (2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)) * (1 / ((m : ℝ) + 1)) := by
    rw [hx]
    field_simp
    ring
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  rw [e, abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) + 1)
      hpos.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)))
      hpos.le]

theorem turnRound_every_resolution (eps : ℝ) (heps : 0 < eps) (t : ℝ) (h1 : -1 ≤ t)
    (h2 : t ≤ 1) :
    ∃ m k : ℕ, k ≤ m + 1 ∧
      |overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
          ((turnRound m)^[k] (fun _ => false)) / ((m : ℝ) + 1) - t| < eps := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / eps)
  obtain ⟨k, hk, hb⟩ := turnRound_to_resolution m t h1 h2
  refine ⟨m, k, hk, lt_of_le_of_lt hb ?_⟩
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h3 : 1 / eps < (m : ℝ) + 1 := by linarith
  have h4 : 1 < eps * ((m : ℝ) + 1) := by
    have h5 := mul_lt_mul_of_pos_left h3 heps
    rwa [mul_one_div_cancel heps.ne'] at h5
  have h6 : 1 / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 1 := one_div_mul_cancel hN.ne'
  nlinarith

theorem turnRound_twice_as_far_is_linear (m k : ℕ) (hk : 2 * k ≤ m + 1) :
    overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
        ((turnRound m)^[2 * k] (fun _ => false)) / ((m : ℝ) + 1)
      = 2 * (overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
          ((turnRound m)^[k] (fun _ => false)) / ((m : ℝ) + 1)) - 1 := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [turnRound_carries_out m false (2 * k) hk, turnRound_carries_out m false k (by omega)]
  push_cast
  field_simp
  ring

theorem turnRound_meets_double_turn_rule_iff (m k : ℕ) (hk : 2 * k ≤ m + 1) :
    overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
        ((turnRound m)^[2 * k] (fun _ => false)) / ((m : ℝ) + 1)
      = 2 * (overlapOn Finset.univ (fun _ : Fin (m + 1) => false)
          ((turnRound m)^[k] (fun _ => false)) / ((m : ℝ) + 1)) ^ 2 - 1
      ↔ k = 0 ∨ 2 * k = m + 1 := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [turnRound_carries_out m false (2 * k) hk, turnRound_carries_out m false k (by omega)]
  have key : ((m : ℝ) + 1 - 2 * ((2 * k : ℕ) : ℝ)) / ((m : ℝ) + 1)
      - (2 * (((m : ℝ) + 1 - 2 * (k : ℝ)) / ((m : ℝ) + 1)) ^ 2 - 1)
      = 4 * ((k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ))) / ((m : ℝ) + 1) ^ 2 := by
    push_cast
    field_simp
    ring
  have hN2 : ((m : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
  constructor
  · intro h
    have h0 : 4 * ((k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ))) / ((m : ℝ) + 1) ^ 2 = 0 := by
      rw [← key, h, sub_self]
    have h1 : (k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ)) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h2 | h2
      · linarith
      · exact absurd h2 hN2
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (Nat.cast_eq_zero.mp h2)
    · right
      have h3 : ((2 * k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_injective h3
  · intro h
    have h1 : (k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ)) = 0 := by
      rcases h with h | h
      · rw [h]
        simp
      · have h3 : ((2 * k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [h]
        push_cast at h3
        rw [mul_eq_zero]
        right
        linarith
    have h0 : 4 * ((k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ))) / ((m : ℝ) + 1) ^ 2 = 0 := by
      rw [h1, mul_zero, zero_div]
    rw [← key] at h0
    linarith

end APFPaper5.K1
