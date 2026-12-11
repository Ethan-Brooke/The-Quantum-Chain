/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_occupant_history
title: If a rearrangement takes the record held one opposition away and its history reaches the opposite record, the relation with the start takes every count value on the way, the second half of the history is the first turned over, and the record is back after twice as many steps
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_MovesAtOccupant (the author's ruling of 2026-11-14 15:41
 HST, RULING_moves_said_of_the_occupant_2026-11-14), Def_APFPaper5_K1_PairParity and
 Def_APFPaper5_K1_AlignmentCount. The relation sentence adopted on 2026-11-13 10:46 HST is the statement
 these theorems split into derived and named parts; it is not consumed. Paper 5 Supplement v7.33:1660-1680.
 FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: MovesOneAwayAt and ReachesOpposite (sentence IV and "through its whole range", in the
 adopted reading). The step is a rearrangement with turn-overs.
statement: (walk_hits_every_level, walk_needs_steps) arithmetic on a sequence that moves by 2 at each step.
 (holdStep_iterate_opposite) a rearrangement with turn-overs, repeated, takes the opposite of a record to
 the opposite of its image. For a rearrangement with turn-overs g and a record v0 that g takes one
 opposition away, with the history of v0 at the opposite record after m steps:
 (history_takes_every_value) for every j up to the number of distinctions n, some step up to m has overlap
 n - 2j with the start; (reaching_the_opposite_takes_card_steps) m is at least n;
 (history_second_half) the record after k + m steps is the opposite of the record after k;
 (history_back_half_overlap) so its overlap with the start is the negative; (history_returns) the record is
 back after m + m steps; (two_steps_not_back_of_reaches_opposite) with two or more distinctions, two steps
 from v0 are not back at v0.
reading: with the ruling, what is assumed is one move at one moment and that the history reaches the
 opposite. "Skips no value", "and back", and "not back in two steps" are conclusions.
not_claimed: that any hold moves; that the history of any hold reaches the opposite; that the way out is the
 shortest (m may exceed n).
-/
import Definitions.Def_APFPaper5_K1_MovesAtOccupant
import Theorems.Thm_APFPaper5_K1_moves_said_of_which_state
import Theorems.Thm_APFPaper5_K1_list_reduced

set_option autoImplicit false
namespace APFPaper5.K1

theorem walk_needs_steps (r : ℕ → ℝ)
    (hstep : ∀ k : ℕ, r (k + 1) = r k + 2 ∨ r (k + 1) = r k - 2) (m : ℕ) :
    r 0 - 2 * (m : ℝ) ≤ r m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero, sub_zero]
  | succ m ih =>
    push_cast
    rcases hstep m with h | h <;> rw [h] <;> linarith

theorem walk_hits_every_level (r : ℕ → ℝ)
    (hstep : ∀ k : ℕ, r (k + 1) = r k + 2 ∨ r (k + 1) = r k - 2) (m j : ℕ)
    (hm : r m ≤ r 0 - 2 * (j : ℝ)) :
    ∃ k : ℕ, k ≤ m ∧ r k = r 0 - 2 * (j : ℝ) := by
  have hint : ∀ k : ℕ, ∃ z : ℤ, r k = r 0 + 2 * (z : ℝ) := by
    intro k
    induction k with
    | zero => exact ⟨0, by rw [Int.cast_zero, mul_zero, add_zero]⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      rcases hstep k with h | h
      · exact ⟨z + 1, by rw [h, hz]; push_cast; ring⟩
      · exact ⟨z - 1, by rw [h, hz]; push_cast; ring⟩
  induction m with
  | zero =>
    have hj : (j : ℝ) ≤ 0 := by linarith
    have hj0 : (j : ℝ) = 0 := le_antisymm hj (Nat.cast_nonneg j)
    exact ⟨0, le_rfl, by rw [hj0, mul_zero, sub_zero]⟩
  | succ m ih =>
    by_cases h : r m ≤ r 0 - 2 * (j : ℝ)
    · obtain ⟨k, hk, e⟩ := ih h
      exact ⟨k, Nat.le_succ_of_le hk, e⟩
    · have hgt : r 0 - 2 * (j : ℝ) < r m := lt_of_not_ge h
      obtain ⟨z, hz⟩ := hint m
      have hz1 : ((-(j : ℤ) : ℤ) : ℝ) < (z : ℝ) := by
        push_cast
        linarith
      have hz2 : -(j : ℤ) + 1 ≤ z := Int.add_one_le_iff.mpr (Int.cast_lt.mp hz1)
      have hz3 : ((-(j : ℤ) + 1 : ℤ) : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr hz2
      push_cast at hz3
      refine ⟨m + 1, le_rfl, ?_⟩
      rcases hstep m with h1 | h1
      · rw [h1] at hm
        linarith
      · rw [h1] at hm ⊢
        linarith

theorem holdStep_iterate_opposite {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (k : ℕ) (v : D → Bool) :
    (holdStep f sigma)^[k] (opposite v) = opposite ((holdStep f sigma)^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact step_commutes_with_opposite (holdStep f sigma) (holdStep_keeps_overlap f sigma) _

theorem history_takes_every_value {D : Type*} [Fintype D] [DecidableEq D] (f : D → Bool)
    (sigma : D ≃ D) (v0 : D → Bool) (hone : MovesOneAwayAt (holdStep f sigma) v0) (m : ℕ)
    (hm : (holdStep f sigma)^[m] v0 = opposite v0) (j : ℕ)
    (hj : j ≤ (Finset.univ : Finset D).card) :
    ∃ k : ℕ, k ≤ m ∧ overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0)
      = ((Finset.univ : Finset D).card : ℝ) - 2 * (j : ℝ) := by
  have h0 : overlapOn Finset.univ v0 ((holdStep f sigma)^[0] v0)
      = ((Finset.univ : Finset D).card : ℝ) := overlap_of_same_alignment _ _
  have hlast : overlapOn Finset.univ v0 ((holdStep f sigma)^[m] v0)
      = -((Finset.univ : Finset D).card : ℝ) := by
    rw [hm, overlap_opposite_right, overlap_of_same_alignment]
  have hj' : (j : ℝ) ≤ ((Finset.univ : Finset D).card : ℝ) := Nat.cast_le.mpr hj
  obtain ⟨k, hk, e⟩ := walk_hits_every_level
    (fun k => overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0))
    (fun k => relation_moves_one_opposition_a_step f sigma v0 hone k) m j
    (by show overlapOn Finset.univ v0 ((holdStep f sigma)^[m] v0)
          ≤ overlapOn Finset.univ v0 ((holdStep f sigma)^[0] v0) - 2 * (j : ℝ)
        rw [hlast, h0]
        linarith)
  refine ⟨k, hk, ?_⟩
  have e' : overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0)
      = overlapOn Finset.univ v0 ((holdStep f sigma)^[0] v0) - 2 * (j : ℝ) := e
  rw [e', h0]

theorem reaching_the_opposite_takes_card_steps {D : Type*} [Fintype D] [DecidableEq D]
    (f : D → Bool) (sigma : D ≃ D) (v0 : D → Bool) (hone : MovesOneAwayAt (holdStep f sigma) v0)
    (m : ℕ) (hm : (holdStep f sigma)^[m] v0 = opposite v0) :
    (Finset.univ : Finset D).card ≤ m := by
  have h0 : overlapOn Finset.univ v0 ((holdStep f sigma)^[0] v0)
      = ((Finset.univ : Finset D).card : ℝ) := overlap_of_same_alignment _ _
  have hlast : overlapOn Finset.univ v0 ((holdStep f sigma)^[m] v0)
      = -((Finset.univ : Finset D).card : ℝ) := by
    rw [hm, overlap_opposite_right, overlap_of_same_alignment]
  have hw := walk_needs_steps
    (fun k => overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0))
    (fun k => relation_moves_one_opposition_a_step f sigma v0 hone k) m
  have hw' : overlapOn Finset.univ v0 ((holdStep f sigma)^[0] v0) - 2 * (m : ℝ)
      ≤ overlapOn Finset.univ v0 ((holdStep f sigma)^[m] v0) := hw
  rw [h0, hlast] at hw'
  have : (((Finset.univ : Finset D).card : ℕ) : ℝ) ≤ (m : ℝ) := by linarith
  exact Nat.cast_le.mp this

theorem history_second_half {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v0 : D → Bool) (m : ℕ) (hm : (holdStep f sigma)^[m] v0 = opposite v0) (k : ℕ) :
    (holdStep f sigma)^[k + m] v0 = opposite ((holdStep f sigma)^[k] v0) := by
  rw [Function.iterate_add_apply, hm, holdStep_iterate_opposite]

theorem history_back_half_overlap {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v0 : D → Bool) (m : ℕ) (hm : (holdStep f sigma)^[m] v0 = opposite v0) (k : ℕ) :
    overlapOn Finset.univ v0 ((holdStep f sigma)^[k + m] v0)
      = -overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0) := by
  rw [history_second_half f sigma v0 m hm k, overlap_opposite_right]

theorem history_returns {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v0 : D → Bool) (m : ℕ) (hm : (holdStep f sigma)^[m] v0 = opposite v0) :
    (holdStep f sigma)^[m + m] v0 = v0 := by
  rw [history_second_half f sigma v0 m hm m, hm, opposite_opposite]

theorem two_steps_not_back_of_reaches_opposite {D : Type*} [Fintype D] [DecidableEq D]
    (hD : 2 ≤ (Finset.univ : Finset D).card) (f : D → Bool) (sigma : D ≃ D) (v0 : D → Bool)
    (hone : MovesOneAwayAt (holdStep f sigma) v0) (m : ℕ)
    (hm : (holdStep f sigma)^[m] v0 = opposite v0) :
    holdStep f sigma (holdStep f sigma v0) ≠ v0 := by
  intro hback
  have halt : ∀ k : ℕ, (holdStep f sigma)^[k] v0 = v0 ∨
      (holdStep f sigma)^[k] v0 = holdStep f sigma v0 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hback])
  have hc : (2 : ℝ) ≤ ((Finset.univ : Finset D).card : ℝ) := by exact_mod_cast hD
  have hone' : overlapOn Finset.univ v0 (holdStep f sigma v0)
      = ((Finset.univ : Finset D).card : ℝ) - 2 := hone
  rcases halt m with h | h
  · rw [hm] at h
    have h1 := overlap_opposite_right Finset.univ v0 v0
    rw [h, overlap_of_same_alignment] at h1
    linarith
  · rw [hm] at h
    rw [← h, overlap_opposite_right, overlap_of_same_alignment] at hone'
    linarith

end APFPaper5.K1
