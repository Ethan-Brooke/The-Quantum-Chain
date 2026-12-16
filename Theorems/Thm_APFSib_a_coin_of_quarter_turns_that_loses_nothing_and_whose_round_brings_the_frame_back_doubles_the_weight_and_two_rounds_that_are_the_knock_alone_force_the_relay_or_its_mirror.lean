/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_coin_of_quarter_turns_that_loses_nothing_and_whose_round_brings_the_frame_back_doubles_the_weight_and_two_rounds_that_are_the_knock_alone_force_the_relay_or_its_mirror
title: A coin of quarter turns that loses nothing and whose round brings the frame back doubles the weight; and two
 rounds that are the knock alone force the relay or its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:13 Pacific: "Let's derive the relays conditions next". Pass 756's two
 conditions (rows 1645 and 1646): the coin doubles the weight, and its round brings the frame back.
status: RESEARCH, record 196. Not of record.
statement: in words, over all 256 coins of quarter turns (kernel decision).
 1. A coin whose cross number is not nought and whose round brings the frame back doubles the weight. So pass 756's
    first condition is not needed beside the second once the coin's cross number is not nought.
 2. So such a coin is a frame of the relay or of its mirror (with row 1646).
 3. Control: without the cross number, the round can bring the frame back by a cube that is nought (16 coins).
 4. A coin whose two rounds are a nonzero whole multiple of the knock, one way or the other, has a cross number not
    nought, brings the frame back and doubles the weight; the multiple is eight.
 5. So two rounds being the knock alone force a frame of the relay or of its mirror.
 6. Every frame of the relay or of its mirror has a cross number not nought and two rounds that are the knock.
 7. Controls: a cross number not nought does not by itself double the weight; and two rounds that are a nonzero
    multiple of one, but not of the knock, do not bring the frame back.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ACoinsCrossNumberACoinThatLosesNothingTwoRoundsThatAreTheKnockACoinsTickAndRoundOnTheGridAStillFieldAndAStillFieldComingToRest
import Theorems.Thm_APFOne_pass_756s_two_conditions_read_in_the_walk_a_ticks_weight_sees_only_the_weight_before_and_a_round_keeps_the_ray_of_every_uniform_field_and_with_both_the_coin_is_the_relay

set_option autoImplicit false

open APFOne.Coins

namespace APFSib.RelayFromRest

/-- 1. Losing nothing and the frame coming back give the doubled weight. -/
theorem a_cross_number_not_nought_and_the_frame_coming_back_give_the_doubled_weight :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      cdet (coin e) ≠ gzero → RoundBringsFrameBack (coin e) → DoublesWeight (coin e) := by
  decide +kernel

/-- 2. So such a coin is a frame of the relay or of its mirror. -/
theorem a_coin_with_cross_number_not_nought_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hd : cdet (coin e) ≠ gzero) (hr : RoundBringsFrameBack (coin e)) :
    (∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM) :=
  every_coin_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror e
    (a_cross_number_not_nought_and_the_frame_coming_back_give_the_doubled_weight e hd hr) hr

/-- 3. Control: without the cross number, a cube that is nought brings the frame back. -/
theorem control_the_frame_comes_back_by_a_cube_that_is_nought_when_the_cross_number_is_nought :
    (∃ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, RoundBringsFrameBack (coin e) ∧ cdet (coin e) = gzero) ∧
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, RoundBringsFrameBack (coin e) → cdet (coin e) = gzero →
      mpow (coin e) 3 = ⟨gzero, gzero, gzero, gzero⟩ := by
  decide +kernel

/-- 4. Two rounds being the knock give the cross number, the frame coming back and the doubled weight. -/
theorem two_rounds_that_are_the_knock_give_the_cross_number_the_frame_coming_back_and_the_doubled_weight :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, TwoRoundsAreTheKnock (coin e) →
      cdet (coin e) ≠ gzero ∧ RoundBringsFrameBack (coin e) ∧ DoublesWeight (coin e) := by
  decide +kernel

/-- 4. And the multiple is eight. -/
theorem two_rounds_that_are_the_knock_are_the_knock_eightfold :
    ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, TwoRoundsAreTheKnock (coin e) →
      (mpow (coin e) 6).a = ⟨0, 8⟩ ∨ (mpow (coin e) 6).a = ⟨0, -8⟩ := by
  decide +kernel

/-- 5. So two rounds being the knock alone force a frame of the relay or of its mirror. -/
theorem two_rounds_that_are_the_knock_alone_force_a_frame_of_the_relay_or_of_its_mirror
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) (h : TwoRoundsAreTheKnock (coin e)) :
    (∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM) :=
  let h4 := two_rounds_that_are_the_knock_give_the_cross_number_the_frame_coming_back_and_the_doubled_weight e h
  every_coin_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror e h4.2.2 h4.2.1

/-- 6. Every frame of the relay or of its mirror has a cross number not nought and two rounds that are the knock. -/
theorem every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_two_rounds_that_are_the_knock :
    ∀ u v n : Fin 4,
      (cdet (frame u v n relayM) ≠ gzero ∧ TwoRoundsAreTheKnock (frame u v n relayM)) ∧
      (cdet (frame u v n mirrorM) ≠ gzero ∧ TwoRoundsAreTheKnock (frame u v n mirrorM)) := by
  decide +kernel

/-- 7. Controls: a cross number not nought does not double the weight by itself; and two rounds that are a nonzero
multiple of one but not of the knock do not bring the frame back. -/
theorem control_the_cross_number_alone_and_two_rounds_a_multiple_of_one_not_the_knock :
    (∃ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, cdet (coin e) ≠ gzero ∧ ¬ DoublesWeight (coin e)) ∧
    (∃ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, cdet (coin e) ≠ gzero ∧ (mpow (coin e) 6).b = gzero ∧
      (mpow (coin e) 6).c = gzero ∧ (mpow (coin e) 6).a = (mpow (coin e) 6).d ∧
      (mpow (coin e) 6).a = ⟨8, 0⟩ ∧ ¬ RoundBringsFrameBack (coin e)) := by
  decide +kernel

end APFSib.RelayFromRest
