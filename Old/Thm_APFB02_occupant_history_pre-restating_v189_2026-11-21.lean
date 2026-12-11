/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_occupant_history
title: Under B02 as read on holds, one move of the occupant and a history that reaches the opposite give: one opposition at every step, every count value on the way, the second half the first turned over, and the occupant back after twice as many steps
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02, second sentence, as read after a
 hold. The readings adopted by the author on 2026-11-14 11:33 HST (APFB02.NothingDrawn,
 APFB02.StillHeldAfter; RULING_hold_readings_2026-11-14). The ruling of 2026-11-14 15:41 HST that "one
 opposition away" is said of the state the occupant is in (RULING_moves_said_of_the_occupant_2026-11-14).
 The relation sentence adopted on 2026-11-13 10:46 HST. "Told apart" (APFB02.ToldApart; the author's
 statement of 2026-11-14 03:12 HST; named) in the last theorem only.
consumes_inputs: B02's second sentence as read after the hold (StillHeldAfter; an adopted reading, not
 derived).
named_hypotheses: hone (the hold takes the occupant's record one opposition away, at one moment) and hopp
 (after m steps the occupant reads the other side of every distinction). These are sentence IV and "through
 its whole range" in the adopted reading; neither is derived. ToldApart in occupant_is_back.
statement: (record_history) if the readings after a map are the readings before, rearranged with turn-overs,
 the record after k steps is the rearrangement applied k times. (occupant_history_of_one_move) under the two
 readings of a hold, with hone and hopp: every step of the occupant's history is one opposition; every
 count value n - 2j is the overlap with the start at some step up to m; the record after k + m steps is the
 record after k turned all over; the record after m + m steps is the record at the start; m is at least the
 number of distinctions. (occupant_is_back) if the region's distinctions tell its states apart, the
 physical object after m + m steps is the one at the start.
reading: what the relation sentence asks of a hold is now two assumptions about the occupant and four
 conclusions.
not_claimed: that a hold moves; that its history reaches the opposite; that the hold is an admitted word of
 any interface.
-/
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFB02_hold_rearranges_distinctions
import Theorems.Thm_APFPaper5_K1_occupant_history

set_option autoImplicit false
namespace APFB02

open APFPaper5.K1

theorem record_history {X D : Type*} (reads : D → X → Bool) (h : X → X) (f : D → Bool)
    (sigma : D ≃ D) (hread : ∀ (d : D) (x : X), reads d (h x) = xor (f d) (reads (sigma d) x))
    (x : X) (k : ℕ) :
    (fun d => reads d (h^[k] x)) = (holdStep f sigma)^[k] (fun d => reads d x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext d
    exact hread d (h^[k] x)

theorem occupant_history_of_one_move {X D : Type*} [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (h : X → X) (hdrawn : NothingDrawn reads h)
    (hafter : StillHeldAfter reads h) (x0 : X)
    (hone : overlapOn Finset.univ (fun d => reads d x0) (fun d => reads d (h x0))
      = ((Finset.univ : Finset D).card : ℝ) - 2)
    (m : ℕ) (hopp : ∀ d : D, reads d (h^[m] x0) = !(reads d x0)) :
    (∀ k : ℕ, overlapOn Finset.univ (fun d => reads d (h^[k] x0))
        (fun d => reads d (h^[k + 1] x0)) = ((Finset.univ : Finset D).card : ℝ) - 2) ∧
    (∀ j : ℕ, j ≤ (Finset.univ : Finset D).card → ∃ k : ℕ, k ≤ m ∧
        overlapOn Finset.univ (fun d => reads d x0) (fun d => reads d (h^[k] x0))
          = ((Finset.univ : Finset D).card : ℝ) - 2 * (j : ℝ)) ∧
    (∀ (k : ℕ) (d : D), reads d (h^[k + m] x0) = !(reads d (h^[k] x0))) ∧
    (∀ d : D, reads d (h^[m + m] x0) = reads d x0) ∧
    (Finset.univ : Finset D).card ≤ m := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn reads h hdrawn hafter
  have hrec := record_history reads h f sigma hread x0
  have h1 : (fun d => reads d (h x0)) = holdStep f sigma (fun d => reads d x0) :=
    funext fun d => hread d x0
  have hone' : MovesOneAwayAt (holdStep f sigma) (fun d => reads d x0) := by
    show overlapOn Finset.univ (fun d => reads d x0) (holdStep f sigma (fun d => reads d x0)) = _
    rw [← h1]
    exact hone
  have hm : (holdStep f sigma)^[m] (fun d => reads d x0) = opposite (fun d => reads d x0) := by
    rw [← hrec m]
    exact funext hopp
  refine ⟨fun k => ?_, fun j hj => ?_, fun k d => ?_, fun d => ?_, ?_⟩
  · rw [hrec k, hrec (k + 1)]
    exact one_away_at_one_moment_is_one_away_always f sigma _ hone' k
  · obtain ⟨k, hk, e⟩ := history_takes_every_value f sigma _ hone' m hm j hj
    exact ⟨k, hk, by rw [hrec k]; exact e⟩
  · have e := history_second_half f sigma (fun d => reads d x0) m hm k
    rw [← hrec (k + m), ← hrec k] at e
    exact congrFun e d
  · have e := history_returns f sigma (fun d => reads d x0) m hm
    rw [← hrec (m + m)] at e
    exact congrFun e d
  · exact reaching_the_opposite_takes_card_steps f sigma _ hone' m hm

theorem occupant_is_back {X Q D : Type*} [Fintype D] [DecidableEq D]
    (Cont : X → Q → Prop) (reads : D → X → Bool) (htold : ToldApart Cont reads) (h : X → X)
    (hdrawn : NothingDrawn reads h) (hafter : StillHeldAfter reads h) (x0 : X)
    (hone : overlapOn Finset.univ (fun d => reads d x0) (fun d => reads d (h x0))
      = ((Finset.univ : Finset D).card : ℝ) - 2)
    (m : ℕ) (hopp : ∀ d : D, reads d (h^[m] x0) = !(reads d x0)) :
    Cont (h^[m + m] x0) = Cont x0 :=
  htold _ _ (occupant_history_of_one_move reads h hdrawn hafter x0 hone m hopp).2.2.2.1

end APFB02
