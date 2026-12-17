/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 755; research, record 196)
name: APFOne_the_round_formalized_three_one_axis_steps_after_the_eighth_turn_the_relay_turns_the_three_maps_round_and_a_turn_at_each_place_by_its_count_gives_the_walk_of_the_other_hand
title: The round formalized: three one-axis steps after the eighth turn; the relay turns the three maps round; and a
 turn at each place by its count gives the walk of the other hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 14:38 Pacific: "Can we formalize this", read as the three readings
 left by pass 754 (MSG 443): the Weyl form, the pairing of hands, and the relay as the ring's two outputs. Used:
 pass 754's moves, maps and lone-start theorem; the grid's tick; the common knock.
status: PROVED for the grid's tick with no links; research rows under record 196. No claim beyond the statement.
statement: (1) The relay turns the three maps round: relay after sigZ is sigX after the relay, sigX goes to sigYn,
 and sigYn back to sigZ. (2) Each move, eight times, is the relay three times after three halves, one per axis:
 plusMap of sigYn on its second-axis side, of sigX on its third, of sigZ on its first. (3) A round of ticks on any
 field, eight times, is the relay three times after three one-axis steps: along the second axis in sigYn's frame,
 the third in sigX's, the first in sigZ's, each step bringing the map's plus half from behind and its minus half
 from ahead. (4) A body diagonal place's count (x + y + z) is the start's and the diagonal's three sides. (5) The
 eight moves, each turned by its diagonal's count, sum to the eighth turn reversed. (6 to 8) Weighed by their side
 along each axis they sum to sigZ, sigYn and sigXn (minus sigX) after it. (9) sigXn squares to nothing done and
 anticommutes with sigZ and sigYn. (10) sigZ after sigYn after sigXn is the knock reversed (the knock three
 times). (11) The knock four times is nothing done, and turns add. (12) Each move goes with the knock and with any
 turn. (13) Read in the frame turned at each place by its count, a round of ticks from a lone start reads, at each
 body diagonal, the turned move of the start so read.
note: What it means. (3) is the round exactly, with no limit: three one-axis steps, each moving one half of a
 Pauli map's frame ahead and the other behind, after the eighth turn; that is the form of Bialynicki-Birula's
 automaton on the body-centred lattice. On a plane wave of momentum k such a step is twice cos k minus i sin k
 times the map, that is twice exp(-ik times the map), so a round is the eighth turn times three such exponentials,
 and for slowly varying fields, to first order, exp(-i(k1 sigZ - k2 sigY + k3 sigX)): the Weyl form. The plane-wave
 and first-order steps are by hand. (1) is why a round is the unit: the relay is the frame's turn of the three maps
 round, and three relays bring the frame back (pass 754, statement 1). (5 to 13) are the pairing of hands made
 exact: in the frame turned at each place by x + y + z, the turn Sib's mirror uses about the origin, the same
 world's round is a walk whose three maps multiply to the knock reversed, the other hand, with its zero moment again
 the eighth turn (reversed). Seen from the first frame, that is the walk at momentum (pi/2)(1, 1, 1). WHAT IT DOES
 NOT SHOW. That the relay is the ring's two outputs: that needs the dictionary from E4's marks to numbers, which is
 a reading on file (record 197), not a theorem. The plane-wave and first-order steps; links; makings; any count or
 weight read as a probability. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARoundAsThreeOneAxisStepsAfterTheEighthTurnTheHalfOfAMapOnASideATurnAtEachPlaceByItsCountAndTheMovesSoTurned
import Theorems.Thm_APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

namespace APFOne.RoundWalk

/-- 1. **The relay turns the three maps round:** `sigZ` to `sigX`, `sigX` to `sigYn`, `sigYn` back to `sigZ`. -/
theorem the_relay_turns_the_three_maps_round (q : Num4) :
    relay (sigZ q) = sigX (relay q) ∧ relay (sigX q) = sigYn (relay q) ∧ relay (sigYn q) = sigZ (relay q) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [relay, sigZ, sigX, sigYn, Num4.mk.injEq]
  omega

/-- 2. Each move, eight times, is the relay three times after three halves: of `sigYn` on its second-axis side, of `sigX` on its third, of `sigZ` on its first. -/
theorem each_move_eight_times_is_the_eighth_turn_after_three_halves (sx sy sz : Bool) (q : Num4) :
    scaleN 8 (roundMove sx sy sz q) =
      relay (relay (relay (plusMap (sgn sx) sigZ (plusMap (sgn sz) sigX (plusMap (sgn sy) sigYn q))))) := by
  obtain ⟨r, x, y, z⟩ := q
  cases sx <;> cases sy <;> cases sz <;>
    simp only [scaleN, roundMove, partOn, relay, plusMap, sgn, sigZ, sigX, sigYn, Num4.mk.injEq, if_true, if_false,
      Bool.false_eq_true] <;> omega

/-- 3. **A round of ticks, eight times, is three one-axis steps after the eighth turn:** along the second axis in `sigYn`'s frame, the third in `sigX`'s, the first in `sigZ`'s. -/
theorem a_round_of_ticks_eight_times_is_three_one_axis_steps_after_the_eighth_turn (ψ : V3 → Num4) (P : V3) :
    scaleN 8 (roundTicks ψ P) = relay (relay (relay (stepAxis 0 sigZ (stepAxis 2 sigX (stepAxis 1 sigYn ψ)) P))) := by
  simp only [roundTicks, tickField, stepAxis, scaleN, addN, plusMap, relay, sigZ, sigX, sigYn, Num4.mk.injEq]
  omega

/-- 4. A body diagonal place's count is the start's and the diagonal's three sides. -/
theorem a_diagonal_places_count_is_the_starts_and_its_three_sides (sx sy sz : Bool) (p0 : V3) :
    placeCount (roundPlace sx sy sz p0) = placeCount p0 + (sgn sx + sgn sy + sgn sz) := by
  simp only [placeCount, roundPlace]
  omega

/-- 4. The turned move, unfolded. -/
theorem turnedMove_eval (sx sy sz : Bool) (q : Num4) :
    turnedMove sx sy sz q = APFSib.Links.iTurn^[((sgn sx + sgn sy + sgn sz) % 4).toNat] (roundMove sx sy sz q) := rfl

/-- 5. The eight turned moves sum to the eighth turn reversed. -/
theorem the_eight_turned_moves_sum_to_the_eighth_turn_reversed (q : Num4) :
    sumTurned (fun _ _ _ => 1) q = scaleN (-1) (relay (relay (relay q))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp [sumTurned, bsum, turnedMove, turnBy, sgn, roundMove, partOn, relay, the_common_knock, scaleN]
  omega

/-- 6. Weighed by their side along the first axis, the turned moves sum to `sigZ` after it. -/
theorem along_the_first_axis_the_turned_moves_weighed_by_their_side_are_sigZ_after_it (q : Num4) :
    sumTurned (fun sx _ _ => sgn sx) q = scaleN (-1) (relay (relay (relay (sigZ q)))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp [sumTurned, bsum, turnedMove, turnBy, sgn, roundMove, partOn, relay, the_common_knock, scaleN, sigZ]
  omega

/-- 7. Along the second axis, to `sigYn` after it. -/
theorem along_the_second_axis_the_turned_moves_weighed_by_their_side_are_sigYn_after_it (q : Num4) :
    sumTurned (fun _ sy _ => sgn sy) q = scaleN (-1) (relay (relay (relay (sigYn q)))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp [sumTurned, bsum, turnedMove, turnBy, sgn, roundMove, partOn, relay, the_common_knock, scaleN, sigYn]
  omega

/-- 8. Along the third axis, to `sigXn` after it. -/
theorem along_the_third_axis_the_turned_moves_weighed_by_their_side_are_sigXn_after_it (q : Num4) :
    sumTurned (fun _ _ sz => sgn sz) q = scaleN (-1) (relay (relay (relay (sigXn q)))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp [sumTurned, bsum, turnedMove, turnBy, sgn, roundMove, partOn, relay, the_common_knock, scaleN, sigXn]
  omega

/-- 9. The turned walk's third map squares to nothing done, and anticommutes with the other two. -/
theorem the_turned_walks_three_maps_square_to_nothing_done_and_anticommute (q : Num4) :
    sigXn (sigXn q) = q ∧ sigZ (sigXn q) = scaleN (-1) (sigXn (sigZ q)) ∧
      sigYn (sigXn q) = scaleN (-1) (sigXn (sigYn q)) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigXn, sigZ, sigYn, scaleN, Num4.mk.injEq]
  omega

/-- 10. **The turned walk's three maps one after another are the knock reversed: the other hand.** -/
theorem the_turned_walks_three_maps_one_after_another_are_the_knock_reversed (q : Num4) :
    sigZ (sigYn (sigXn q)) = APFSib.Links.iTurn (APFSib.Links.iTurn (APFSib.Links.iTurn q)) := by
  rw [the_common_knock, the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp [sigZ, sigYn, sigXn]

/-- 11. The knock four times is nothing done. -/
theorem the_knock_four_times_is_nothing_done (q : Num4) : APFSib.Links.iTurn^[4] q = q := by
  obtain ⟨r, x, y, z⟩ := q
  simp [Function.iterate_succ_apply', the_common_knock]

/-- 11. So the knock taken k times is the knock taken k modulo four times. -/
theorem the_knock_taken_k_times_is_it_taken_k_mod_four_times (k : ℕ) (q : Num4) :
    APFSib.Links.iTurn^[k] q = APFSib.Links.iTurn^[k % 4] q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 4
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      rw [Function.iterate_add_apply, the_knock_four_times_is_nothing_done, ih m (by omega)]
      congr 1
      omega

/-- 11. Turns add. -/
theorem turnBy_add (a b : ℤ) (q : Num4) : turnBy (a + b) q = turnBy a (turnBy b q) := by
  unfold turnBy
  rw [← Function.iterate_add_apply, the_knock_taken_k_times_is_it_taken_k_mod_four_times ((a % 4).toNat + (b % 4).toNat),
    the_knock_taken_k_times_is_it_taken_k_mod_four_times ((a + b) % 4).toNat]
  congr 1
  omega

/-- 12. Each move goes with the knock. -/
theorem each_move_goes_with_the_knock (sx sy sz : Bool) (q : Num4) :
    roundMove sx sy sz (APFSib.Links.iTurn q) = APFSib.Links.iTurn (roundMove sx sy sz q) := by
  rw [the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  cases sx <;> cases sy <;> cases sz <;> simp [roundMove, partOn, relay] <;> omega

/-- 12. So each move goes with any turn. -/
theorem each_move_goes_with_a_turn (n : ℤ) (sx sy sz : Bool) (q : Num4) :
    roundMove sx sy sz (turnBy n q) = turnBy n (roundMove sx sy sz q) := by
  unfold turnBy
  generalize (n % 4).toNat = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', each_move_goes_with_the_knock, ih]

/-- 13. **Read in the frame turned at each place by its count, a round of ticks from a lone start reads the turned moves.** -/
theorem in_the_frame_turned_at_each_place_by_its_count_a_round_reads_the_turned_moves (p0 : V3) (q : Num4)
    (sx sy sz : Bool) :
    turnBy (placeCount (roundPlace sx sy sz p0)) (roundTicks (onlyAt p0 q) (roundPlace sx sy sz p0)) =
      turnedMove sx sy sz (turnBy (placeCount p0) q) := by
  rw [a_round_of_ticks_from_a_lone_start_reads_each_move_at_its_body_diagonal,
    a_diagonal_places_count_is_the_starts_and_its_three_sides, turnedMove, each_move_goes_with_a_turn, add_comm,
    turnBy_add]

end APFOne.RoundWalk
