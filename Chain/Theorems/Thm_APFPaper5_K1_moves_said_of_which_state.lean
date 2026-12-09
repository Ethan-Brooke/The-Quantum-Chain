/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_moves_said_of_which_state
title: "One opposition away" said of the record held, at one moment, holds along the whole history, moves the relation one opposition a step and retraces; said of every record, the hold never takes a record more than two oppositions from its start
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_Moves, Def_APFPaper5_K1_PairParity and
 Def_APFPaper5_K1_AlignmentCount. The two readings of sentence IV of NOTE_derivation_pass_35_2026-11-13 that
 were put to the author in passes 43 and 45. The relation sentence adopted by the author on 2026-11-13 10:46
 HST ("carries the relation between two distinctions through its whole range and back, and the way back
 retraces the way out") is the statement these are measured against; it is not consumed. Paper 5 Supplement
 v7.33:1660-1680 (a reversible step is an isometry of the ledger). FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: sentence IV, in one reading or the other, where a theorem takes it as a hypothesis. The
 step is a rearrangement with turn-overs, which is what the readings of a hold adopted on 2026-11-14 11:33
 HST give (RULING_hold_readings_2026-11-14).
statement: for a rearrangement with turn-overs g on the records of a finite region and a record v0:
 (one_away_at_one_moment_is_one_away_always) if g takes v0 one opposition away, every step of the history of
 v0 is one opposition. (two_steps_not_back_always) if two steps from v0 are not back at v0, two steps are
 never back along the history. (relation_moves_one_opposition_a_step) then the overlap of the record with
 its start changes by exactly 2 at every step. (way_back_retraces) if the record is back after N steps, its
 overlap with the start after N - k steps is its overlap after k steps.
 (moving_every_record_stays_near) if g takes every record one opposition away and is never back in two
 steps, no record is ever more than two oppositions from where it began.
 (moving_every_record_never_reaches_the_opposite) so, with three or more distinctions, no record is ever
 carried to its opposite.
reading: said of the record held, sentence IV is a statement about one moment; "and back" and "the way back
 retraces the way out" then follow, and what is left of the relation sentence is "through its whole range".
 Said of every record, a hold cannot carry the relation of a region of three or more distinctions through
 its whole range.
not_claimed: which reading is meant; that any hold moves; that a hold carries the relation through its whole
 range (the turn of pass 43 does, as a supplied map).
-/
import Theorems.Thm_APFPaper5_K1_moves_iff_quarter_turn
import Theorems.Thm_APFPaper5_K1_two_marks_minimum
import Theorems.Thm_APFPaper5_K1_hold_turns_one_over
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper5.K1

theorem holdStep_iterate_keeps_overlap {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (k : ℕ) (x y : D → Bool) :
    overlapOn Finset.univ ((holdStep f sigma)^[k] x) ((holdStep f sigma)^[k] y)
      = overlapOn Finset.univ x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', holdStep_keeps_overlap, ih]

theorem one_away_at_one_moment_is_one_away_always {D : Type*} [Fintype D] (f : D → Bool)
    (sigma : D ≃ D) (v0 : D → Bool)
    (h : overlapOn Finset.univ v0 (holdStep f sigma v0)
      = ((Finset.univ : Finset D).card : ℝ) - 2) (k : ℕ) :
    overlapOn Finset.univ ((holdStep f sigma)^[k] v0) ((holdStep f sigma)^[k + 1] v0)
      = ((Finset.univ : Finset D).card : ℝ) - 2 := by
  rw [Function.iterate_add_apply, holdStep_iterate_keeps_overlap]
  exact h

theorem two_steps_not_back_always {D : Type*} (f : D → Bool) (sigma : D ≃ D) (v0 : D → Bool)
    (h : holdStep f sigma (holdStep f sigma v0) ≠ v0) (k : ℕ) :
    (holdStep f sigma)^[k + 2] v0 ≠ (holdStep f sigma)^[k] v0 := by
  intro e
  rw [Function.iterate_add_apply] at e
  exact h ((holdStep_injective f sigma).iterate k e)

theorem relation_moves_one_opposition_a_step {D : Type*} [Fintype D] [DecidableEq D]
    (f : D → Bool) (sigma : D ≃ D) (v0 : D → Bool)
    (h : overlapOn Finset.univ v0 (holdStep f sigma v0)
      = ((Finset.univ : Finset D).card : ℝ) - 2) (k : ℕ) :
    overlapOn Finset.univ v0 ((holdStep f sigma)^[k + 1] v0)
        = overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0) + 2 ∨
      overlapOn Finset.univ v0 ((holdStep f sigma)^[k + 1] v0)
        = overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0) - 2 := by
  obtain ⟨c, hc⟩ := one_apart_of_overlap _ _
    (one_away_at_one_moment_is_one_away_always f sigma v0 h k)
  rw [hc, overlap_update, side_not]
  have hab : side (v0 c) * side ((holdStep f sigma)^[k] v0 c) = 1 ∨
      side (v0 c) * side ((holdStep f sigma)^[k] v0 c) = -1 := by
    cases v0 c <;> cases (holdStep f sigma)^[k] v0 c <;> norm_num [side]
  have e : side (v0 c) * (-side ((holdStep f sigma)^[k] v0 c) - side ((holdStep f sigma)^[k] v0 c))
      = -2 * (side (v0 c) * side ((holdStep f sigma)^[k] v0 c)) := by ring
  rw [e]
  rcases hab with h1 | h1
  · right
    rw [h1]
    ring
  · left
    rw [h1]
    ring

theorem way_back_retraces {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v0 : D → Bool) (N k : ℕ) (hk : k ≤ N) (hret : (holdStep f sigma)^[N] v0 = v0) :
    overlapOn Finset.univ v0 ((holdStep f sigma)^[N - k] v0)
      = overlapOn Finset.univ v0 ((holdStep f sigma)^[k] v0) := by
  have e : (holdStep f sigma)^[k] ((holdStep f sigma)^[N - k] v0) = v0 := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hk, hret]
  have h1 := holdStep_iterate_keeps_overlap f sigma k v0 ((holdStep f sigma)^[N - k] v0)
  rw [e] at h1
  rw [← h1, overlap_comm]

theorem side_mul_ge (a b : Bool) : -1 ≤ side a * side b := by
  cases a <;> cases b <;> norm_num [side]

theorem overlap_ge_of_agree_off_pair {D : Type*} [Fintype D] [DecidableEq D] (v w : D → Bool)
    (d1 d2 : D) (hne : d1 ≠ d2) (hoff : ∀ d : D, d ≠ d1 → d ≠ d2 → w d = v d) :
    ((Finset.univ : Finset D).card : ℝ) - 4 ≤ overlapOn Finset.univ v w := by
  have e : w = Function.update (Function.update v d1 (w d1)) d2 (w d2) := by
    funext d
    by_cases h2 : d = d2
    · rw [h2, Function.update_self]
    · rw [Function.update_of_ne h2]
      by_cases h1 : d = d1
      · rw [h1, Function.update_self]
      · rw [Function.update_of_ne h1, hoff d h1 h2]
  have h1 := side_mul_ge (v d1) (w d1)
  have h2 := side_mul_ge (v d2) (w d2)
  have s1 := side_mul_self (v d1)
  have s2 := side_mul_self (v d2)
  have key : overlapOn Finset.univ v
      (Function.update (Function.update v d1 (w d1)) d2 (w d2))
      = ((Finset.univ : Finset D).card : ℝ) + side (v d1) * (side (w d1) - side (v d1))
        + side (v d2) * (side (w d2) - side (v d2)) := by
    rw [overlap_update, overlap_update, overlap_of_same_alignment,
      Function.update_of_ne (fun h => hne h.symm)]
  rw [e, key]
  nlinarith

theorem quarterOn_iterate_off_pair {D : Type*} [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2)
    (v : D → Bool) (k : ℕ) (d : D) (h1 : d ≠ d1) (h2 : d ≠ d2) :
    (quarterOn d1 d2)^[k] v d = v d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', (quarterOn_apply d1 d2 hne _).2.2 d h1 h2, ih]

theorem moving_every_record_stays_near {D : Type*} [Fintype D] [DecidableEq D] (f : D → Bool)
    (sigma : D ≃ D) (hmove : MovesOneAway (holdStep f sigma))
    (hnot : TwoStepsNotBack (holdStep f sigma)) (v : D → Bool) (k : ℕ) :
    ((Finset.univ : Finset D).card : ℝ) - 4
      ≤ overlapOn Finset.univ v ((holdStep f sigma)^[k] v) := by
  obtain ⟨d1, d2, hne, hq⟩ := (moves_iff_quarter_turn f sigma).mp ⟨hmove, hnot⟩
  rw [hq]
  exact overlap_ge_of_agree_off_pair v _ d1 d2 hne
    (fun d h1 h2 => quarterOn_iterate_off_pair d1 d2 hne v k d h1 h2)

theorem moving_every_record_never_reaches_the_opposite {D : Type*} [Fintype D] [DecidableEq D]
    (hD : 3 ≤ Fintype.card D) (f : D → Bool) (sigma : D ≃ D)
    (hmove : MovesOneAway (holdStep f sigma)) (hnot : TwoStepsNotBack (holdStep f sigma))
    (v : D → Bool) (k : ℕ) :
    (holdStep f sigma)^[k] v ≠ opposite v := by
  intro e
  have h := moving_every_record_stays_near f sigma hmove hnot v k
  rw [e, overlap_opposite_right, overlap_of_same_alignment, Finset.card_univ] at h
  have hc : (3 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
  linarith

end APFPaper5.K1
