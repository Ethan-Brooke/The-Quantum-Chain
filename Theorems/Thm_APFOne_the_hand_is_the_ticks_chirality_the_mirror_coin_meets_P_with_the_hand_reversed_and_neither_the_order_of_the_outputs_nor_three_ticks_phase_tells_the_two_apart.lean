/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 729; research, record 196)
name: APFOne_the_hand_is_the_ticks_chirality_the_mirror_coin_meets_P_with_the_hand_reversed_and_neither_the_order_of_the_outputs_nor_three_ticks_phase_tells_the_two_apart
title: The hand is the tick's chirality: the mirror coin meets P with the hand reversed, and neither the order of
 the outputs nor three ticks' phase tells the two apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 11:56 Pacific: "do both" (B29 and B32). B32: Sib's question of MSG 481,
 whether the orientation fixed under record 200 (row 1520) makes the hand of records 209 and 212 no convention.
 Built on rows 1580 to 1582.
status: PROVED (standard axioms).
statement: in words. The hand names the axis after the present one, the next, by the second unit, so that the
 present axis's turn times the next's is the third's. The mirror coin is (a + b, minus i (a minus b)) on a way's
 two parts.
 1. Two relays are 1 + i times the mirror coin.
 2. The mirror coin carries the turn of the axis named third to the present axis's place, the first's to the
    second's and the second's to the third's: it lays the number along the axis named third.
 3. With the hand reversed (the next axis named by the third unit), the mirror coin meets P at one tick (2) and at
    two (3).
 4. It does not meet P with the hand as named.
 5. Three of the mirror coin are the number times 2 minus 2i; three relays, times 2 plus 2i (row 1580).
 6. The knock does not tell the hand by three ticks: three ticks of the relay, each followed by the knock, turn the
    number as three of the mirror coin do.
 7. Reading a way's two outputs the other way round does not reverse the hand: the relay so read is the relay
    followed by the present axis's turn reversed, and it still meets P as named.
note: What it shows. Under P (record 209), each hand picks out one coin up to a Gaussian number: the relay for the
 hand as named, the mirror coin for the other. The two are the tick's two chiralities: which way round the three
 axes the coin lays the number. The tree does not fix which. Record 200's one order of the outputs keeps the hand
 (7), and the three-tick phase differs only by a power of the knock, which no record sees (5, 6). Row 1520 orients
 the squares of one plane and is not linked to the cycle of three axes. So the hand stays a named convention, or a
 chirality to be ruled or derived from elsewhere. Research row: not an installed count change (record 196). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_premise_P_holds_of_the_grids_own_coin_and_a_coin_meets_row_1581s_premises_just_when_it_is_the_relay_times_a_gaussian_number

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFOne.TickRule

namespace APFOne.TheHand

/-- 1. Two relays, taken apart by 1 + i: on a way's two parts it is (a + b, minus i (a minus b)). -/
theorem two_relays_are_one_plus_i_times_the_mirror_coin (q : Num4) :
    APFPaper6.MarkWorld.relay (APFPaper6.MarkWorld.relay q) =
      cmul 1 1 ⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ := by
  ext <;> simp [APFPaper6.MarkWorld.relay, cmul] <;> ring

/-- 2. The mirror coin carries the third axis's turn to the present axis's place, the first's to the second's
and the second's to the third's: it lays the number along the axis named third, the other way round the cycle. -/
theorem the_mirror_coin_lays_the_number_along_the_axis_named_third (q : Num4) :
    (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) (farTurn unitK q) =
        farTurn unitI ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q) ∧
      (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) (farTurn unitI q) =
        farTurn unitJ ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q) ∧
      (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) (farTurn unitJ q) =
        farTurn unitK ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [farTurn, qmul, unitI, unitJ, unitK] <;> ring

/-- 3. Under the mirror naming, the mirror coin meets P at two ticks too: two of it carry the turn of the axis named
next to the present axis's. -/
theorem the_mirror_coin_meets_P_with_the_hand_reversed_at_two_ticks (q : Num4) :
    (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4))
        ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) (farTurn unitJ q)) =
      farTurn unitI ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4))
        ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q)) := by
  ext <;> simp [farTurn, qmul, unitI, unitJ] <;> ring

/-- 4. The mirror coin does not meet P with the hand as named: it does not carry the turn of the axis named next
to the present axis's. -/
theorem the_mirror_coin_does_not_meet_P_with_the_hand_as_named :
    ¬ ∀ q : Num4, (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) (farTurn unitJ q) =
      farTurn unitI ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q) := by
  intro h
  have := congrArg Num4.r (h ⟨1, 0, 0, 0⟩)
  simp [farTurn, qmul, unitI, unitJ] at this

/-- 5. Three of the mirror coin are the number times 2 minus 2i; three relays are the number times 2 plus 2i. -/
theorem three_mirror_coins_are_the_number_times_two_minus_two_i (q : Num4) :
    (fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4))
        ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4))
          ((fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4)) q)) = cmul 2 (-2) q := by
  ext <;> simp [cmul] <;> ring

/-- 6. The knock does not tell the hand by three ticks: three ticks of the relay followed by the knock turn the
number as three of the mirror coin do. -/
theorem three_ticks_of_the_relay_and_the_knock_turn_the_number_as_three_of_the_mirror_coin (q : Num4) :
    quarter (APFPaper6.MarkWorld.relay (quarter (APFPaper6.MarkWorld.relay
      (quarter (APFPaper6.MarkWorld.relay q))))) = cmul 2 (-2) q := by
  ext <;> simp [quarter, APFPaper6.MarkWorld.relay, cmul] <;> ring

/-- 7. Exchanging a way's two parts (reading its two outputs the other way round) does not reverse the hand: the
relay, read with the parts exchanged, is the relay followed by the present axis's turn reversed. -/
theorem the_relay_read_with_the_parts_exchanged_is_the_relay_then_the_present_axis_turned_back (q : Num4) :
    (fun q : Num4 => (⟨q.y, q.z, q.r, q.x⟩ : Num4))
        (APFPaper6.MarkWorld.relay ((fun q : Num4 => (⟨q.y, q.z, q.r, q.x⟩ : Num4)) q)) =
      farTurn ⟨0, -1, 0, 0⟩ (APFPaper6.MarkWorld.relay q) := by
  ext <;> simp [APFPaper6.MarkWorld.relay, farTurn, qmul] <;> ring

/-- 7. So the relay read with the parts exchanged still meets P with the hand as named. -/
theorem the_relay_read_with_the_parts_exchanged_meets_P_with_the_hand_as_named (q : Num4) :
    farTurn ⟨0, -1, 0, 0⟩ (APFPaper6.MarkWorld.relay (farTurn unitJ q)) =
      farTurn unitI (farTurn ⟨0, -1, 0, 0⟩ (APFPaper6.MarkWorld.relay q)) := by
  ext <;> simp [APFPaper6.MarkWorld.relay, farTurn, qmul, unitI, unitJ] <;> ring

end APFOne.TheHand
