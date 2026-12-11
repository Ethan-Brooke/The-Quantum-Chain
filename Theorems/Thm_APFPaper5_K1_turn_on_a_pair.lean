/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_turn_on_a_pair
title: A rearrangement whose double step turns a record all over makes that record and its next a pair with no overlap, and acts on the two numbers a record has with that pair as a quarter turn; four distinctions suffice; one number cannot do it; whole numbers stop at the quarter
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statements of 2026-11-13 18:19 and 18:21 HST. Def_APFPaper5_K1_RegionSymmetries.
 Thm_APFPaper5_K1_two_marks_minimum. Thm_APFPaper5_K3_exchange_needs_room (mirror_has_no_half).
 Thm_APFB01_reversal_and_the_rate (the present records do not fix the next).
consumes_inputs: none.
statement: let sigma rearrange the distinctions of a finite family and let v0 be an alignment with
 v0 after two steps equal to the opposite of v0 (hhalf).
 (turn_mixes_the_pair) for every alignment x, the overlap of the next x with v0 is minus the overlap of x
 with the next v0, and the overlap of the next x with the next v0 is the overlap of x with v0.
 (pair_has_no_overlap) v0 and its next have overlap zero. (record_of_a_quarter_turn_is_balanced) v0 holds as
 many distinctions on one side as on the other. (four_steps_return) four steps bring v0 back.
 (present_number_does_not_fix_the_next) for a nonempty family two alignments have the same overlap with v0
 now and different overlaps with v0 after one step.
 (four_distinctions_quarter_turn) four distinctions moved round, with two on each side, meet hhalf.
 (one_number_has_no_quarter_turn) no scaling of a single real number, done twice, is the change of sign.
 (no_whole_number_at_the_eighth) no two whole numbers a and n, n not zero, have twice a squared equal to n
 squared.
reading: the pair (v0, next v0) is a pair of records a turn mixes. A record's two numbers with that pair move
 as a point moves under a quarter turn: (a, b) goes to (-b, a). The second number is what the first number
 alone leaves open about the next step. The count gives the quarter turn exactly and no exact eighth.
not_claimed: that an admitted hold is such a rearrangement (a swap of two distinctions is a rearrangement
 that undoes itself in two steps and mixes nothing); a continuous range (the last theorem is an obstruction
 to exact finer turns in whole-number counts); that an interface is the two-component model; the upper half
 of FIRST-ORDER.
-/
import Theorems.Thm_APFPaper5_K1_two_marks_minimum
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFPaper5.K1

theorem turn_mixes_the_pair {D : Type*} [Fintype D] (sigma : D ≃ D) (v0 : D → Bool)
    (hhalf : ∀ d : D, v0 (sigma (sigma d)) = !(v0 d)) (x : D → Bool) :
    overlapOn Finset.univ (rearrange sigma x) v0
        = - overlapOn Finset.univ x (rearrange sigma v0) ∧
      overlapOn Finset.univ (rearrange sigma x) (rearrange sigma v0)
        = overlapOn Finset.univ x v0 := by
  refine ⟨?_, overlap_rearrange sigma x v0⟩
  have e : opposite (rearrange sigma (rearrange sigma v0)) = v0 := by
    funext d
    unfold opposite rearrange
    rw [hhalf, Bool.not_not]
  calc overlapOn Finset.univ (rearrange sigma x) v0
      = overlapOn Finset.univ (rearrange sigma x)
          (opposite (rearrange sigma (rearrange sigma v0))) := by rw [e]
    _ = - overlapOn Finset.univ (rearrange sigma x) (rearrange sigma (rearrange sigma v0)) :=
        overlap_opposite_right _ _ _
    _ = - overlapOn Finset.univ x (rearrange sigma v0) := by rw [overlap_rearrange]

theorem pair_has_no_overlap {D : Type*} [Fintype D] (sigma : D ≃ D) (v0 : D → Bool)
    (hhalf : ∀ d : D, v0 (sigma (sigma d)) = !(v0 d)) :
    overlapOn Finset.univ v0 (rearrange sigma v0) = 0 := by
  have h := (turn_mixes_the_pair sigma v0 hhalf v0).1
  have c := overlap_comm Finset.univ (rearrange sigma v0) v0
  linarith

theorem record_of_a_quarter_turn_is_balanced {D : Type*} [Fintype D] (sigma : D ≃ D)
    (v0 : D → Bool) (hhalf : ∀ d : D, v0 (sigma (sigma d)) = !(v0 d)) :
    ∑ d, side (v0 d) = 0 := by
  have h1 : ∑ d, side (v0 (sigma (sigma d))) = ∑ d, side (v0 d) := by
    rw [Equiv.sum_comp sigma (fun d => side (v0 (sigma d))),
      Equiv.sum_comp sigma (fun d => side (v0 d))]
  have h2 : ∑ d, side (v0 (sigma (sigma d))) = - ∑ d, side (v0 d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun d _ => by rw [hhalf, side_not])
  linarith

theorem four_steps_return {D : Type*} (sigma : D ≃ D) (v0 : D → Bool)
    (hhalf : ∀ d : D, v0 (sigma (sigma d)) = !(v0 d)) :
    rearrange sigma (rearrange sigma (rearrange sigma (rearrange sigma v0))) = v0 := by
  funext d
  unfold rearrange
  rw [hhalf, hhalf, Bool.not_not]

theorem present_number_does_not_fix_the_next {D : Type*} [Fintype D] [Nonempty D]
    (sigma : D ≃ D) (v0 : D → Bool) (hhalf : ∀ d : D, v0 (sigma (sigma d)) = !(v0 d)) :
    ∃ x x' : D → Bool,
      overlapOn Finset.univ x v0 = overlapOn Finset.univ x' v0 ∧
      overlapOn Finset.univ (rearrange sigma x) v0
        ≠ overlapOn Finset.univ (rearrange sigma x') v0 := by
  have h0 := pair_has_no_overlap sigma v0 hhalf
  have c := overlap_comm Finset.univ (rearrange sigma v0) v0
  have hc : (0 : ℝ) < ((Finset.univ : Finset D).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr Finset.univ_nonempty)
  refine ⟨rearrange sigma v0, opposite (rearrange sigma v0), ?_, ?_⟩
  · rw [overlap_opposite_left]
    linarith
  · rw [(turn_mixes_the_pair sigma v0 hhalf (rearrange sigma v0)).1,
      (turn_mixes_the_pair sigma v0 hhalf (opposite (rearrange sigma v0))).1,
      overlap_opposite_left, overlap_of_same_alignment]
    intro h
    linarith

theorem four_distinctions_quarter_turn :
    ∀ d : Fin 4, twoAndTwo (shift4 (shift4 d)) = !(twoAndTwo d) := by decide

theorem one_number_has_no_quarter_turn (c : ℝ) : ¬ ∀ a : ℝ, c * (c * a) = -a := by
  intro h
  have h1 := h 1
  nlinarith [mul_self_nonneg c]

theorem no_whole_number_at_the_eighth : ∀ n a : ℕ, 2 * (a * a) = n * n → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h
    by_contra hn
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have e1 : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by ring
      rw [e1] at h
      obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
      · have e2 : (2 * c) * (2 * c) = 2 * (2 * (c * c)) := by ring
        rw [e2] at h
        have h2 : 2 * (c * c) = k * k := by omega
        have hk : k < 2 * k := by omega
        have h3 := ih k hk c h2
        omega
      · have e2 : (2 * c + 1) * (2 * c + 1) = 2 * (2 * (c * c) + 2 * c) + 1 := by ring
        rw [e2] at h
        omega
    · have e1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := by ring
      rw [e1] at h
      omega

end APFPaper5.K1
