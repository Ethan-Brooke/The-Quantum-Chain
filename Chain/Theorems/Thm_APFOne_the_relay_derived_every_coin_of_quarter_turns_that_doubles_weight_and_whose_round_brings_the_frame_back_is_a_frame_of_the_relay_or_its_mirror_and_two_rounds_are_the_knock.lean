/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 756; research, record 196)
name: APFOne_the_relay_derived_every_coin_of_quarter_turns_that_doubles_weight_and_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_its_mirror_and_two_rounds_are_the_knock
title: The relay derived: every coin of quarter turns that doubles the weight and whose round brings the frame back is
 a frame of the relay or of its mirror, and two rounds of it are the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:18 Pacific: "Derive the two final items", then "You dropped the
 thread". Item two: the relay as the ring's two outputs (MSG 444). Used: the grid's relay; row 476's even split
 (Stokes); row 1640's axes in turn; the ring's knock.
status: PROVED, by finite check (decide +kernel) over all 256 coins of quarter turns; research rows under record 196.
 No claim beyond the statement.
statement: A coin is a two-by-two matrix acting on a way's two parts. (8) A Gaussian integer of weight one is a quarter
 turn, so a coin of Gaussian integers that splits evenly has quarter-turn entries. (1) Of the 256 coins of quarter
 turns, every one that doubles the weight (orthogonal columns) and whose cube is a multiple of one (a round of three
 ticks, one per axis, brings the frame back) is a frame of the relay or a frame of its mirror. A frame is a turn of
 each part, the same at every tick, and a common turn of both parts at every tick. (6) The two are never the same
 coin. (5) Both meet the conditions. (2) Two rounds of every such coin are the knock, i, or the knock reversed, -i,
 scaled by eight. (3) The relay's are the knock; its mirror's, the knock reversed. (4) For every such coin the walk
 its three ticks make has its moves summing to the coin cubed, and three moments, one per axis, that square to that
 sum squared and anticommute. Their product is i times the sum cubed for a frame of the relay, and -i times it for a
 frame of its mirror. (7) The relay as a matrix is the grid's relay.
note: What it means. The relay is not chosen. Given numbers that are Gaussian integers (record 198), an even split
 that doubles the weight (row 476's condition), and a round of three ticks, one per axis, that brings the frame back,
 the coin is the grid's relay or its mirror, up to a frame. And for every such coin, two rounds are the ring's
 knock, in one sense or the other. So the relay is forced by the ring's quarter turn and the grid's three axes,
 together with those two conditions, up to one choice: the hand. The hand is the knock's sense, and it is the sign
 of the product of the walk's three maps (pass 754, statement 12). This replaces the reading "the relay is the
 ring's two outputs" with a derivation; the ring enters through its quarter turns and its knock, not through E4's
 marks. Row 476 found the quarter turn forced by the even split; this adds the round. WHAT IT DOES NOT SHOW. That
 the even split, or the round's bringing the frame back, holds of any world on file as an input: both are
 conditions here. Which hand: that stays the knock's sense (record 200). The part exchange is not a frame here: it
 reverses the directions of the parts, and it is the mirror. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.Def_APFOne_ACoinOnAWaysTwoPartsWithQuarterTurnEntriesItsPowersAFrameOfItAndTheRoundWalkItsThreeTicksMakeWithTheMovesAndTheirMoments
set_option autoImplicit false

namespace APFOne.Coins

/-- 1. **Every coin of quarter turns that doubles the weight and whose round brings the frame back is a frame of the relay or a frame of its mirror.** -/
theorem every_coin_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, DoublesWeight (coin e) → RoundBringsFrameBack (coin e) →
      (∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM) := by
  decide +kernel

/-- 2. **Two rounds of every such coin are the knock, one way or the other**, scaled by eight. -/
theorem two_rounds_of_every_such_coin_are_the_knock_one_way_or_the_other :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, DoublesWeight (coin e) → RoundBringsFrameBack (coin e) →
      mpow (coin e) 6 = mscal ⟨0, 8⟩ mone ∨ mpow (coin e) 6 = mscal ⟨0, -8⟩ mone := by
  decide +kernel

/-- 3. The relay's two rounds are the knock; its mirror's, the knock reversed. -/
theorem the_relays_two_rounds_are_the_knock_and_its_mirrors_the_knock_reversed :
    mpow relayM 6 = mscal ⟨0, 8⟩ mone ∧ mpow mirrorM 6 = mscal ⟨0, -8⟩ mone := by
  decide +kernel

/-- 4. **For every such coin, the walk's moments are the coin cubed and three maps that square to it and anticommute; their product is the knock for a frame of the relay, and the knock reversed for a frame of its mirror.** -/
theorem every_such_coins_walk_has_three_anticommuting_maps_whose_product_is_the_knock_for_a_frame_of_the_relay_and_the_knock_reversed_for_a_frame_of_its_mirror :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, DoublesWeight (coin e) → RoundBringsFrameBack (coin e) →
      moment0 (coin e) = mpow (coin e) 3 ∧
      mmul (momentX (coin e)) (momentX (coin e)) = mmul (moment0 (coin e)) (moment0 (coin e)) ∧
      mmul (momentY (coin e)) (momentY (coin e)) = mmul (moment0 (coin e)) (moment0 (coin e)) ∧
      mmul (momentZ (coin e)) (momentZ (coin e)) = mmul (moment0 (coin e)) (moment0 (coin e)) ∧
      madd (mmul (momentX (coin e)) (momentY (coin e))) (mmul (momentY (coin e)) (momentX (coin e))) = mscal gzero mone ∧
      madd (mmul (momentY (coin e)) (momentZ (coin e))) (mmul (momentZ (coin e)) (momentY (coin e))) = mscal gzero mone ∧
      madd (mmul (momentX (coin e)) (momentZ (coin e))) (mmul (momentZ (coin e)) (momentX (coin e))) = mscal gzero mone ∧
      (((∃ u v n : Fin 4, coin e = frame u v n relayM) ∧
          mmul (momentX (coin e)) (mmul (momentY (coin e)) (momentZ (coin e))) =
            mscal ⟨0, 1⟩ (mpow (moment0 (coin e)) 3)) ∨
       ((∃ u v n : Fin 4, coin e = frame u v n mirrorM) ∧
          mmul (momentX (coin e)) (mmul (momentY (coin e)) (momentZ (coin e))) =
            mscal ⟨0, -1⟩ (mpow (moment0 (coin e)) 3))) := by
  decide +kernel

/-- 5. The relay and its mirror meet both conditions. -/
theorem the_relay_doubles_weight_and_its_round_brings_the_frame_back :
    DoublesWeight relayM ∧ RoundBringsFrameBack relayM ∧ DoublesWeight mirrorM ∧ RoundBringsFrameBack mirrorM := by
  decide +kernel

/-- 6. No frame of the relay is a frame of its mirror. -/
theorem no_frame_of_the_relay_is_a_frame_of_its_mirror :
    ∀ u v n u' v' n' : Fin 4, frame u v n relayM ≠ frame u' v' n' mirrorM := by
  decide +kernel

/-- 7. The relay as a matrix is the grid's relay, `MarkWorld.relay`. -/
theorem the_relay_as_a_matrix_is_the_grids_relay (q : APFPaper6.TurnRule3.Num4) :
    gadd (gmul relayM.a ⟨q.r, q.x⟩) (gmul relayM.b ⟨q.y, q.z⟩) =
        ⟨(APFPaper6.MarkWorld.relay q).r, (APFPaper6.MarkWorld.relay q).x⟩ ∧
      gadd (gmul relayM.c ⟨q.r, q.x⟩) (gmul relayM.d ⟨q.y, q.z⟩) =
        ⟨(APFPaper6.MarkWorld.relay q).y, (APFPaper6.MarkWorld.relay q).z⟩ := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [gadd, gmul, relayM, APFPaper6.MarkWorld.relay, GI.mk.injEq]
  omega

/-- 8. A Gaussian integer of weight one is a quarter turn: so an even split of a coin of Gaussian integers has quarter-turn entries. -/
theorem a_gaussian_integer_of_weight_one_is_a_quarter_turn (g : GI) (h : g.re * g.re + g.im * g.im = 1) :
    ∃ n : Fin 4, g = qturn n := by
  obtain ⟨a, b⟩ := g
  simp only at h
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg b, mul_self_nonneg (a + 1), mul_self_nonneg (a - 1)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg (b + 1), mul_self_nonneg (b - 1)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

end APFOne.Coins
