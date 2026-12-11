/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_on_the_span_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_the_parallelogram_law_and_scaling_down_cannot_be_dropped
title: On the span, a score that adds across the corners, is kept by the quarter turn and is doubled by each
 way's relay meets the parallelogram law, and "not raised by scaling down" cannot be dropped
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-02 09:23 Pacific: "proceed", on this seat's line before it: "Next I type the first
 item on the order of work: that the three behaviours, asked on the span, give the law there". Row 277 of
 2026-12-01 (APFSib.RelayThm), whose item 10 asked the law on the span beside the three behaviours on whole
 joints, and whose note said so. The note of row 273, which said by hand that the law and a score never below
 nought do not give a table. The operations on the eight real parts are those of APFSib.SpanOps.
status: PROVED, from the files named. On the span the law is no longer asked: it follows from the three
 behaviours asked there. One condition of size is still asked, and item 6 shows it cannot be dropped. None of
 the conditions is derived from the six inputs.
statement: in words. A score here is any real number given to eight real parts, a joint's two numbers in the
 order of coords8. The three behaviours, asked of every eight real parts: the score adds across the four
 corners; the common quarter turn keeps it; each way's relay doubles it.
 1. On whole joints the corners, the quarter turn and the two relays on real parts are the world's own: the
    part on a heading, the common quarter turn, the relay of each number, and the same after the two ways
    are exchanged.
 2. A score with the three behaviours meets the parallelogram law on the eight real parts.
 3. It has the three behaviours on whole joints as row 277 asks them.
 4. If it is also never below nought and not raised by scaling down, it is the first corner unit's score times
    the sum of the squares of the eight parts.
 5. Where that number is not nought its shares are the world's weights, with meetings read and with meetings
    held or read; and for the one world, at every s0 whose carriers share a parity, the far end as ruled gives
    them by the trace rule.
 6. The limit. There is a score with the three behaviours on the span that is never below nought and not
    nought at the first corner unit, that is raised by one scaling down of that unit, and that is not the
    unit's score times the sum of the squares.
note: What it shows. Row 277's item 10 holds with the law dropped, when the three behaviours are asked on the
 span and not on whole joints alone. What it does not show. That a score is said of a joint's number at all,
 or of real parts. That it adds across the corners, that the quarter turn keeps it, or that a relay doubles
 it: none is derived from the six. That a thing scaled down scores no more: that is still asked, and item 6
 says it must be. The score of item 6 is built from a reading of the reals in rationals that adds, is not
 nought at one and is nought at the root of two; such a reading is had by choice and is not written out.
 Nothing here says a score or a share is a probability. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Definitions.Def_APFSib_TheFourCornersTheCommonQuarterTurnAndEachWaysRelayOnTheEightRealPartsOfAJoint
import Theorems.Thm_APFSib_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_the_relay_is_the_units_score_times_the_weight_with_no_table_no_law_and_no_tally_asked

set_option autoImplicit false

namespace APFSib.SpanRelayThm

section OnWholeJoints

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Score APFSib.SpanOps

/-- **On whole joints the four corners on real parts are the world's parts on a heading.** -/
theorem on_whole_joints_the_corners_on_real_parts_are_the_worlds_parts_on_a_heading (J : Joint2) :
    coords8 (partOn true J.1, ⟨0, 0, 0, 0⟩) = corner0 (coords8 J) ∧
    coords8 (partOn false J.1, ⟨0, 0, 0, 0⟩) = corner1 (coords8 J) ∧
    coords8 (⟨0, 0, 0, 0⟩, partOn true J.2) = corner2 (coords8 J) ∧
    coords8 (⟨0, 0, 0, 0⟩, partOn false J.2) = corner3 (coords8 J) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [coords8, corner0, partOn]
  · funext i
    fin_cases i <;> simp [coords8, corner1, partOn]
  · funext i
    fin_cases i <;> simp [coords8, corner2, partOn]
  · funext i
    fin_cases i <;> simp [coords8, corner3, partOn]

/-- **On whole joints the quarter turn on real parts is the world's common quarter turn.** -/
theorem on_whole_joints_the_quarter_turn_on_real_parts_is_the_worlds_common_quarter_turn (J : Joint2) :
    coords8 (jquarter J) = quarterR (coords8 J) := by
  funext i
  fin_cases i <;> simp [coords8, quarterR, jquarter, quarter]

/-- **On whole joints the second way's relay on real parts is the world's relay of each number.** -/
theorem on_whole_joints_the_second_ways_relay_on_real_parts_is_the_worlds_relay_of_each_number (J : Joint2) :
    coords8 (relay J.1, relay J.2) = relaySecondR (coords8 J) := by
  funext i
  fin_cases i <;> simp [coords8, relaySecondR, relay]

/-- **On whole joints the first way's relay on real parts is the world's relay after the two ways are
exchanged, exchanged back.** -/
theorem on_whole_joints_the_first_ways_relay_on_real_parts_is_the_worlds_relay_with_the_ways_exchanged
    (J : Joint2) :
    coords8 (swapJ (relay (swapJ J).1, relay (swapJ J).2)) = relayFirstR (coords8 J) := by
  funext i
  fin_cases i <;> simp [coords8, relayFirstR, relay, swapJ]

end OnWholeJoints

section TheLaw

open APFSib.SpanOps

/-- **On the span, a score that adds across the four corners, that the common quarter turn keeps and that each
way's relay doubles meets the parallelogram law.** -/
theorem on_the_span_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_the_parallelogram_law
    (Q : (Fin 8 → ℝ) → ℝ)
    (hA : ∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v))
    (hT : ∀ v, Q (quarterR v) = Q v)
    (hR2 : ∀ v, Q (relaySecondR v) = 2 * Q v)
    (hR1 : ∀ v, Q (relayFirstR v) = 2 * Q v)
    (a b : Fin 8 → ℝ) :
    Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b := by
  -- the score of eight parts is the sum of the scores of its four corners
  have hA' : ∀ p q r s t u w z : ℝ, Q ![p, q, r, s, t, u, w, z] =
      Q ![p, q, 0, 0, 0, 0, 0, 0] + Q ![0, 0, r, s, 0, 0, 0, 0] + Q ![0, 0, 0, 0, t, u, 0, 0] +
      Q ![0, 0, 0, 0, 0, 0, w, z] := by
    intro p q r s t u w z
    have h := hA ![p, q, r, s, t, u, w, z]
    simpa [corner0, corner1, corner2, corner3] using h
  have Q0 : Q ![0, 0, 0, 0, 0, 0, 0, 0] = 0 := by
    have h := hA' 0 0 0 0 0 0 0 0
    linarith
  -- the second way's relay: the second corner scores as the first
  have h1 : ∀ p q : ℝ, Q ![0, 0, p, q, 0, 0, 0, 0] = Q ![p, q, 0, 0, 0, 0, 0, 0] := by
    intro p q
    have h := hR2 ![p, q, 0, 0, 0, 0, 0, 0]
    have e : relaySecondR ![p, q, 0, 0, 0, 0, 0, 0] = ![p, q, p, q, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp [relaySecondR]
    rw [e, hA' p q p q 0 0 0 0] at h
    linarith
  -- the first way's relay: the third corner scores as the first
  have h2 : ∀ p q : ℝ, Q ![0, 0, 0, 0, p, q, 0, 0] = Q ![p, q, 0, 0, 0, 0, 0, 0] := by
    intro p q
    have h := hR1 ![p, q, 0, 0, 0, 0, 0, 0]
    have e : relayFirstR ![p, q, 0, 0, 0, 0, 0, 0] = ![p, q, 0, 0, p, q, 0, 0] := by
      funext i
      fin_cases i <;> simp [relayFirstR]
    rw [e, hA' p q 0 0 p q 0 0] at h
    linarith
  -- and the fourth as the third
  have h3 : ∀ p q : ℝ, Q ![0, 0, 0, 0, 0, 0, p, q] = Q ![p, q, 0, 0, 0, 0, 0, 0] := by
    intro p q
    have h := hR2 ![0, 0, 0, 0, p, q, 0, 0]
    have e : relaySecondR ![0, 0, 0, 0, p, q, 0, 0] = ![0, 0, 0, 0, p, q, p, q] := by
      funext i
      fin_cases i <;> simp [relaySecondR]
    rw [e, hA' 0 0 0 0 p q p q] at h
    have h' := h2 p q
    linarith
  -- the quarter turn at the first corner
  have hq : ∀ p q : ℝ, Q ![-q, p, 0, 0, 0, 0, 0, 0] = Q ![p, q, 0, 0, 0, 0, 0, 0] := by
    intro p q
    have h := hT ![p, q, 0, 0, 0, 0, 0, 0]
    have e : quarterR ![p, q, 0, 0, 0, 0, 0, 0] = ![-q, p, 0, 0, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp [quarterR]
    rw [e] at h
    exact h
  -- the law at the first corner: the relay of (p, q) beside (s, -r)
  have hP2 : ∀ p q r s : ℝ, Q ![p + r, q + s, 0, 0, 0, 0, 0, 0] + Q ![p - r, q - s, 0, 0, 0, 0, 0, 0] =
      2 * Q ![p, q, 0, 0, 0, 0, 0, 0] + 2 * Q ![r, s, 0, 0, 0, 0, 0, 0] := by
    intro p q r s
    have h := hR2 ![p, q, s, -r, 0, 0, 0, 0]
    have e : relaySecondR ![p, q, s, -r, 0, 0, 0, 0] = ![p + r, q + s, p - r, q - s, 0, 0, 0, 0] := by
      funext i
      fin_cases i <;> simp [relaySecondR]
      ring
    rw [e, hA' (p + r) (q + s) (p - r) (q - s) 0 0 0 0, h1 (p - r) (q - s), hA' p q s (-r) 0 0 0 0,
      h1 s (-r)] at h
    have h' := hq s (-r)
    rw [neg_neg] at h'
    linarith
  -- so the score is the first corner's score of each of the four pairs, added
  have hQ : ∀ v : Fin 8 → ℝ, Q v = Q ![v 0, v 1, 0, 0, 0, 0, 0, 0] + Q ![v 2, v 3, 0, 0, 0, 0, 0, 0] +
      Q ![v 4, v 5, 0, 0, 0, 0, 0, 0] + Q ![v 6, v 7, 0, 0, 0, 0, 0, 0] := by
    intro v
    have e : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] := by
      funext i
      fin_cases i <;> rfl
    have h := hA' (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    rw [← e, h1, h2, h3] at h
    exact h
  rw [hQ (a + b), hQ (a - b), hQ a, hQ b]
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith [hP2 (a 0) (a 1) (b 0) (b 1), hP2 (a 2) (a 3) (b 2) (b 3), hP2 (a 4) (a 5) (b 4) (b 5),
    hP2 (a 6) (a 7) (b 6) (b 7)]

end TheLaw

section TheWeight

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Score APFSib.SpanOps

/-- **A score with the three behaviours on the span has them on whole joints, as row 277 asks them.** -/
theorem a_score_with_the_three_behaviours_on_the_span_has_them_on_whole_joints
    (Q : (Fin 8 → ℝ) → ℝ)
    (hA : ∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v))
    (hT : ∀ v, Q (quarterR v) = Q v)
    (hR2 : ∀ v, Q (relaySecondR v) = 2 * Q v)
    (hR1 : ∀ v, Q (relayFirstR v) = 2 * Q v) :
    (∀ J : Joint2, Q (coords8 J) =
      Q (coords8 (partOn true J.1, ⟨0, 0, 0, 0⟩)) + Q (coords8 (partOn false J.1, ⟨0, 0, 0, 0⟩)) +
      Q (coords8 (⟨0, 0, 0, 0⟩, partOn true J.2)) + Q (coords8 (⟨0, 0, 0, 0⟩, partOn false J.2))) ∧
    (∀ J : Joint2, Q (coords8 (jquarter J)) = Q (coords8 J)) ∧
    (∀ J : Joint2, Q (coords8 (relay J.1, relay J.2)) = 2 * Q (coords8 J)) ∧
    (∀ J : Joint2, Q (coords8 (swapJ (relay (swapJ J).1, relay (swapJ J).2))) = 2 * Q (coords8 J)) := by
  refine ⟨fun J => ?_, fun J => ?_, fun J => ?_, fun J => ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := on_whole_joints_the_corners_on_real_parts_are_the_worlds_parts_on_a_heading J
    rw [e0, e1, e2, e3]
    exact hA (coords8 J)
  · rw [on_whole_joints_the_quarter_turn_on_real_parts_is_the_worlds_common_quarter_turn J]
    exact hT (coords8 J)
  · rw [on_whole_joints_the_second_ways_relay_on_real_parts_is_the_worlds_relay_of_each_number J]
    exact hR2 (coords8 J)
  · rw [on_whole_joints_the_first_ways_relay_on_real_parts_is_the_worlds_relay_with_the_ways_exchanged J]
    exact hR1 (coords8 J)

/-- The first corner unit of a whole joint is the first of the eight real parts set to one. -/
theorem the_first_corner_unit_on_real_parts :
    coords8 (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [coords8]

/-- **On the span, a score with the three behaviours that is never below nought and not raised by scaling down
is the first corner unit's score times the sum of the squares of the eight parts.** The law is not asked. -/
theorem on_the_span_a_score_with_the_three_behaviours_never_below_nought_and_not_raised_by_scaling_down_is_the_units_score_times_the_sum_of_the_squares
    (Q : (Fin 8 → ℝ) → ℝ)
    (hA : ∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v))
    (hT : ∀ v, Q (quarterR v) = Q v)
    (hR2 : ∀ v, Q (relaySecondR v) = 2 * Q v)
    (hR1 : ∀ v, Q (relayFirstR v) = 2 * Q v)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (v : Fin 8 → ℝ) :
    Q v = Q ![1, 0, 0, 0, 0, 0, 0, 0] * ∑ i, v i * v i := by
  obtain ⟨wA, wT, wR2, wR1⟩ := a_score_with_the_three_behaviours_on_the_span_has_them_on_whole_joints Q hA hT hR2 hR1
  have h := APFSib.RelayThm.a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_units_score_times_the_sum_of_the_squares
    Q (on_the_span_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_the_parallelogram_law
      Q hA hT hR2 hR1) hN hM wA wT wR2 wR1 v
  rw [the_first_corner_unit_on_real_parts] at h
  exact h

end TheWeight

section Shares

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare APFSib.SpanOps

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}

/-- **Where the first corner unit's score is not nought, the share such a score gives is the world's weight,
with meetings read and with meetings held or read.** -/
theorem where_the_units_score_is_not_nought_the_share_of_a_score_with_the_three_behaviours_on_the_span_is_the_worlds_weight
    (Q : (Fin 8 → ℝ) → ℝ)
    (hA : ∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v))
    (hT : ∀ v, Q (quarterR v) = Q v)
    (hR2 : ∀ v, Q (relaySecondR v) = 2 * Q v)
    (hR1 : ∀ v, Q (relayFirstR v) = 2 * Q v)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hU : Q ![1, 0, 0, 0, 0, 0, 0, 0] ≠ 0) (σ : JMix) :
    (∀ x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool),
      shareOf Q σ x = APFSib.JointFrag.jointWeight σ x) ∧
    (∀ x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool),
      shareOfH Q σ x = jointWeightH σ x) := by
  obtain ⟨wA, wT, wR2, wR1⟩ := a_score_with_the_three_behaviours_on_the_span_has_them_on_whole_joints Q hA hT hR2 hR1
  rw [← the_first_corner_unit_on_real_parts] at hU
  exact APFSib.RelayThm.the_share_of_a_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays_is_the_worlds_weight
    Q (on_the_span_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_the_parallelogram_law
      Q hA hT hR2 hR1) hN hM wA wT wR2 wR1 hU σ

end Shares

section TheOneWorld

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFrag
  APFSib.JointFragH APFSib.Score APFSib.ScoreShare APFSib.SpanShare APFSib.SpanOps
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFSib.ResRetry APFSib.PrepProg APFSib.CZResource

/-- **For the one world, the far end as ruled gives, by the trace rule, the shares of every score with the
three behaviours on the span that is never below nought and not raised by scaling down.** -/
theorem for_the_one_world_the_far_end_as_ruled_gives_the_shares_of_every_score_with_the_three_behaviours_on_the_span
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (s0 : Fin 4 → Sit) (hs0 : par (s0 0).2.2 = par (s0 1).2.2)
    (Q : (Fin 8 → ℝ) → ℝ)
    (hA : ∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v))
    (hT : ∀ v, Q (quarterR v) = Q v)
    (hR2 : ∀ v, Q (relaySecondR v) = 2 * Q v)
    (hR1 : ∀ v, Q (relayFirstR v) = 2 * Q v)
    (hN : ∀ a, 0 ≤ Q a)
    (hM : ∀ (t : ℝ) (a : Fin 8 → ℝ), 0 ≤ t → t ≤ 1 → Q (t • a) ≤ Q a)
    (hU : Q ![1, 0, 0, 0, 0, 0, 0, 0] ≠ 0) :
    (∃ R : APFTarget.SoundRep (jointFragment sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcs sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcs sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOf Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) ∧
    (∃ R : APFTarget.SoundRep (jointFragmentH sem oneWorldMeets s0),
      APFTarget.ProcessRep R (jointProcsH sem oneWorldMeets s0) ∧ APFTarget.KSaturationClosure R ∧
      APFTarget.KProcessUnitary R (jointProcsH sem oneWorldMeets s0) ∧
      ∀ (σ : JMix) (x : Σ t : TreeM (JAct4H (fun _ => Fin 4) oneWorldMeets) (jsem4H sem oneWorldMeets) s0,
          (Fin (leafNM t) → Bool)),
        shareOfH Q σ x = (APFTarget.tr (R.ρ σ * R.e x)).re) := by
  obtain ⟨wA, wT, wR2, wR1⟩ := a_score_with_the_three_behaviours_on_the_span_has_them_on_whole_joints Q hA hT hR2 hR1
  rw [← the_first_corner_unit_on_real_parts] at hU
  exact APFSib.RelayThm.for_the_one_world_the_far_end_as_ruled_gives_the_shares_of_every_score_on_the_span_that_on_whole_joints_adds_across_the_corners_is_kept_by_the_quarter_turn_and_doubled_by_the_relays
    sem h0 h1 h2 h3 s0 hs0 Q
    (on_the_span_a_score_that_adds_across_the_corners_is_kept_by_the_quarter_turn_and_is_doubled_by_each_ways_relay_meets_the_parallelogram_law
      Q hA hT hR2 hR1) hN hM wA wT wR2 wR1 hU

end TheOneWorld

section TheLimit

open APFSib.SpanOps

/-- **The limit: on the span, "not raised by scaling down" cannot be dropped.** There is a score with the three
behaviours that is never below nought and not nought at the first corner unit, that one scaling down of that
unit raises, and that is not the unit's score times the sum of the squares. -/
theorem on_the_span_a_score_with_the_three_behaviours_never_below_nought_can_be_raised_by_scaling_down_and_then_is_not_the_units_score_times_the_sum_of_the_squares :
    ∃ Q : (Fin 8 → ℝ) → ℝ,
      (∀ v, Q v = Q (corner0 v) + Q (corner1 v) + Q (corner2 v) + Q (corner3 v)) ∧
      (∀ v, Q (quarterR v) = Q v) ∧
      (∀ v, Q (relaySecondR v) = 2 * Q v) ∧
      (∀ v, Q (relayFirstR v) = 2 * Q v) ∧
      (∀ v, 0 ≤ Q v) ∧
      Q ![1, 0, 0, 0, 0, 0, 0, 0] ≠ 0 ∧
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q ![1, 0, 0, 0, 0, 0, 0, 0] < Q (t • ![1, 0, 0, 0, 0, 0, 0, 0])) ∧
      ¬ ∀ v, Q v = Q ![1, 0, 0, 0, 0, 0, 0, 0] * ∑ i, v i * v i := by
  -- one is not a rational number times the root of two
  have hx : (1 : ℝ) ∉ Submodule.span ℚ ({Real.sqrt 2} : Set ℝ) := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def] at hq
    by_cases hq0 : q = 0
    · rw [hq0] at hq
      simp at hq
    · exact (irrational_sqrt_two.ratCast_mul hq0).ne_one hq
  -- so some reading of the reals in rationals adds, is not nought at one and is nought at the root of two
  obtain ⟨f, hf1, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hfs : f (Real.sqrt 2) = 0 := by
    have hm : f (Real.sqrt 2) ∈ (Submodule.span ℚ ({Real.sqrt 2} : Set ℝ)).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [hf] at hm
    exact (Submodule.mem_bot ℚ).mp hm
  have hadd : ∀ x y : ℝ, ((f (x + y) : ℚ) : ℝ) = (f x : ℝ) + (f y : ℝ) := by
    intro x y
    rw [map_add, Rat.cast_add]
  have hone : ((f (1 : ℝ) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast hf1
  have hroot : ((f (Real.sqrt 2) : ℚ) : ℝ) = 0 := by
    rw [hfs, Rat.cast_zero]
  have htwo : ((f (2 : ℝ) : ℚ) : ℝ) = 2 * (f (1 : ℝ) : ℝ) := by
    have h := hadd 1 1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    linarith
  have hpos : (0 : ℝ) < (f (1 : ℝ) : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun v => ∑ i, ((f (v i) : ℚ) : ℝ) ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp [Fin.sum_univ_eight, corner0, corner1, corner2, corner3]
    ring
  · intro v
    simp [Fin.sum_univ_eight, quarterR]
    ring
  · intro v
    simp [Fin.sum_univ_eight, relaySecondR]
    ring
  · intro v
    simp [Fin.sum_univ_eight, relayFirstR]
    ring
  · intro v
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · simp [Fin.sum_univ_eight]
    exact hf1
  · refine ⟨2 - Real.sqrt 2, by nlinarith, by nlinarith, ?_⟩
    simp [Fin.sum_univ_eight, htwo, hroot]
    nlinarith
  · intro h
    have h' := h ![Real.sqrt 2, 0, 0, 0, 0, 0, 0, 0]
    simp [Fin.sum_univ_eight, hroot, hss] at h'
    exact hf1 h'

end TheLimit

end APFSib.SpanRelayThm
