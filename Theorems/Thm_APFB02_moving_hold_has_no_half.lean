/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_moving_hold_has_no_half
title: Under B02 as read on holds, no hold taken twice is the quarter turn of one pair of a finite region's distinctions
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02, second sentence. The two readings
 adopted by the author on 2026-11-14 11:33 HST (RULING_hold_readings_2026-11-14): APFB02.NothingDrawn and
 APFB02.StillHeldAfter. Paper 5 Supplement v7.33:1714-1723 (connectedness is what supplies a quarter turn).
consumes_inputs: B02's second sentence as a hypothesis (AllSidesHeld), and as read after the hold
 (StillHeldAfter, an adopted reading, not derived).
named_hypotheses: none beyond the two adopted readings.
statement: (moving_hold_has_no_half) let every combination of sides of a finite region be held, let nothing
 be drawn by the map k and B02's second sentence still hold after it. Then k taken twice is not the quarter
 turn of a pair d1, d2 with every other distinction read as before.
reading: the hold that sentence IV leaves (pass 42) is not two equal holds one after the other. In the
 Supplement a quarter turn is reached through a connected family of smaller turns; on the records of a finite
 region, under the adopted readings, there is no smaller turn of one pair.
not_claimed: that the Supplement's family does not exist; it acts on a carrier with real components, which
 this theorem says nothing about.
-/
import Theorems.Thm_APFB02_hold_rearranges_distinctions
import Theorems.Thm_APFPaper5_K1_moves_iff_quarter_turn
import Theorems.Thm_APFPaper5_K1_no_half_of_a_quarter_turn

set_option autoImplicit false
namespace APFB02

open APFPaper5.K1

theorem moving_hold_has_no_half {X D : Type*} [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (k : X → X) (hall : AllSidesHeld reads)
    (hdrawn : NothingDrawn reads k) (hafter : StillHeldAfter reads k) (d1 d2 : D) (hne : d1 ≠ d2)
    (hq : ∀ x : X, reads d1 (k (k x)) = !(reads d2 x) ∧ reads d2 (k (k x)) = reads d1 x ∧
      ∀ d : D, d ≠ d1 → d ≠ d2 → reads d (k (k x)) = reads d x) : False := by
  obtain ⟨sigma, f, hread⟩ := rearranged_of_nothing_drawn reads k hdrawn hafter
  apply no_hold_is_half_a_quarter_turn d1 d2 hne f sigma
  intro v
  obtain ⟨x, hx⟩ := hall v
  obtain ⟨q1, q2, q3⟩ := hq x
  obtain ⟨a1, a2, a3⟩ := quarterOn_apply d1 d2 hne v
  funext d
  have hL : holdStep f sigma (holdStep f sigma v) d = reads d (k (k x)) := by
    rw [double_step_apply, hread d (k x), hread (sigma d) x, hx (sigma (sigma d))]
    cases f d <;> cases f (sigma d) <;> cases v (sigma (sigma d)) <;> rfl
  rw [hL]
  by_cases h1 : d = d1
  · rw [h1, a1, q1, hx d2]
  · by_cases h2 : d = d2
    · rw [h2, a2, q2, hx d1]
    · rw [a3 d h1 h2, q3 d h1 h2, hx d]

end APFB02
