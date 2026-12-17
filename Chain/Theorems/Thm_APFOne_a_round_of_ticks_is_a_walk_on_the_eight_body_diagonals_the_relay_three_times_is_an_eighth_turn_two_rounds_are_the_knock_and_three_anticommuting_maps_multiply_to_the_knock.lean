/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 754; research, record 196)
name: APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock
title: A round of ticks is a walk on the eight body diagonals: the relay three times is an eighth turn, two rounds
 are the knock, and three anticommuting maps multiply to the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 08:19 Pacific: "I'm getting the sense that the 8 modulator and the
 grid are related"; 12:00: "Yes", to type the exact parts of NOTE pass 753. Used: the grid's tick on the whole field
 (tickField), the relay and a number's part on one side, and the common knock (APFSib.Links.iTurn).
status: PROVED for the grid's tick with no links; research rows under record 196. No claim beyond the statement.
statement: (1) The relay three times turns a number by 2 + 2i on both parts. (2) The common knock is i on both parts.
 (3) Two rounds of the relay are the knock scaled by eight. (4) Four rounds turn the number over, scaled by
 sixty-four. (5) A round of ticks, along the second axis, the third, then the first, from a lone start reads at each
 body diagonal (one step along each axis, on its side) that diagonal's move: the relay and the part on the move's
 side, three times. (6) It reads eight places only, and from a lone start is nought off the body diagonals. (7) The
 eight moves sum to the relay three times. (8 to 10) Weighed by their side along the first, second and third axis,
 the moves sum to sigZ, sigYn and sigX after the relay three times. (11) Each of the three maps done twice is nothing
 done, and any two of them taken in either order differ by a sign. (12) The three maps one after another, sigZ
 after sigYn after sigX, are the knock. (13) Each move leaves one part only, and carries a unit on either part to
 weight one. (14) The eight moves together carry eight times the weight.
note: What it means. A round of ticks with no links is a walk on the eight body diagonals with two parts. Each move
 is of rank one, and the round keeps weight up to its scale. Its frame comes back after a round, an eighth turn
 (1); two rounds are the ring's knock (3). The three maps of (8 to 10) are a way's two parts under three Pauli
 matrices, sigma z, minus sigma y and sigma x; (11) is their algebra, and (12) says their product is the knock, i,
 so the three are a right-handed triple and the knock's sense fixes the hand. Physics, by hand: for fields that
 vary slowly from place to place, (7 to 10) give a round as the eighth turn times one minus i times the sum of each
 axis's map times the momentum along it, to first order: the form of the Weyl equation, as in the unitary automata
 of Bialynicki-Birula and of D'Ariano and Perinotti on this lattice. That limit, and the pairing of hands where the
 walk's bands touch (NOTE pass 753, by script), are readings, not typed. WHAT IT DOES NOT SHOW. That the relay is
 the ring's own two outputs; any map from the ring's eight marks to the eight diagonals; links; makings; the
 continuum limit. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARoundOfTicksAsMovesOnTheEightBodyDiagonalsTheMoveAlongEachTheWeightedSumOfTheMovesAndTheThreePauliMapsOnAWaysTwoParts
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Mathlib.Tactic.Ring

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

namespace APFOne.RoundWalk

/-- 1. The relay three times turns a number by 2 + 2i on both parts: an eighth turn, at the scale √8. -/
theorem the_relay_three_times_turns_by_two_plus_two_i (q : Num4) :
    relay (relay (relay q)) = ⟨2 * q.r - 2 * q.x, 2 * q.r + 2 * q.x, 2 * q.y - 2 * q.z, 2 * q.y + 2 * q.z⟩ := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [relay, Num4.mk.injEq]
  omega

/-- 2. The common knock is i on both parts. -/
theorem the_common_knock (q : Num4) : APFSib.Links.iTurn q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [APFSib.Links.iTurn, APFPaper6.TurnRule3.turnInPlace, qmul, Num4.mk.injEq]
  omega

/-- 3. **Two rounds of the relay are the knock**, scaled by eight. -/
theorem two_rounds_of_the_relay_are_the_knock_scaled_by_eight (q : Num4) :
    relay (relay (relay (relay (relay (relay q))))) = scaleN 8 (APFSib.Links.iTurn q) := by
  rw [the_relay_three_times_turns_by_two_plus_two_i, the_relay_three_times_turns_by_two_plus_two_i,
    the_common_knock]
  simp only [scaleN, Num4.mk.injEq]
  omega

/-- 4. Four rounds turn the number over, scaled by sixty-four. -/
theorem four_rounds_of_the_relay_turn_over (q : Num4) :
    relay (relay (relay (relay (relay (relay (relay (relay (relay (relay (relay (relay q)))))))))))
      = scaleN (-64) q := by
  rw [the_relay_three_times_turns_by_two_plus_two_i, the_relay_three_times_turns_by_two_plus_two_i,
    the_relay_three_times_turns_by_two_plus_two_i, the_relay_three_times_turns_by_two_plus_two_i]
  simp only [scaleN, Num4.mk.injEq]
  omega

theorem step_pp (a : ℤ) : (a + 1 + 1 = a) ↔ False := ⟨fun h => by omega, False.elim⟩
theorem step_mm (a : ℤ) : (a + -1 - 1 = a) ↔ False := ⟨fun h => by omega, False.elim⟩

/-- 5. **A round of ticks from a lone start reads, at each body diagonal, that diagonal's move.** -/
theorem a_round_of_ticks_from_a_lone_start_reads_each_move_at_its_body_diagonal
    (p0 : V3) (q : Num4) (sx sy sz : Bool) :
    roundTicks (onlyAt p0 q) (roundPlace sx sy sz p0) = roundMove sx sy sz q := by
  obtain ⟨a, b, c⟩ := p0
  cases sx <;> cases sy <;> cases sz <;>
    simp [roundTicks, tickField, onlyAt, roundPlace, sgn, ahead, behind, roundMove, partOn, relay, step_pp, step_mm]

/-- 6. A round of ticks at a place reads the field at eight places only. -/
theorem a_round_of_ticks_reads_eight_places (ψ : V3 → Num4) (P : V3)
    (h1 : ψ (behind 1 (behind 2 (behind 0 P))) = ⟨0, 0, 0, 0⟩)
    (h2 : ψ (ahead 1 (behind 2 (behind 0 P))) = ⟨0, 0, 0, 0⟩)
    (h3 : ψ (behind 1 (ahead 2 (behind 0 P))) = ⟨0, 0, 0, 0⟩)
    (h4 : ψ (ahead 1 (ahead 2 (behind 0 P))) = ⟨0, 0, 0, 0⟩)
    (h5 : ψ (behind 1 (behind 2 (ahead 0 P))) = ⟨0, 0, 0, 0⟩)
    (h6 : ψ (ahead 1 (behind 2 (ahead 0 P))) = ⟨0, 0, 0, 0⟩)
    (h7 : ψ (behind 1 (ahead 2 (ahead 0 P))) = ⟨0, 0, 0, 0⟩)
    (h8 : ψ (ahead 1 (ahead 2 (ahead 0 P))) = ⟨0, 0, 0, 0⟩) :
    roundTicks ψ P = ⟨0, 0, 0, 0⟩ := by
  simp only [roundTicks, tickField, h1, h2, h3, h4, h5, h6, h7, h8]
  simp [relay]

/-- 6. So from a lone start it is nought off the eight body diagonals. -/
theorem a_round_of_ticks_from_a_lone_start_is_nought_off_the_body_diagonals (p0 : V3) (q : Num4) (P : V3)
    (hP : ∀ sx sy sz : Bool, P ≠ roundPlace sx sy sz p0) :
    roundTicks (onlyAt p0 q) P = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := p0
  obtain ⟨x, y, z⟩ := P
  have k : ∀ (u v w : ℤ), u * u = 1 → v * v = 1 → w * w = 1 →
      (⟨x + u, y + v, z + w⟩ : V3) ≠ ⟨a, b, c⟩ := by
    intro u v w hu hv hw e
    simp only [V3.mk.injEq] at e
    have hu' : u = 1 ∨ u = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hv' : v = 1 ∨ v = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hw' : w = 1 ∨ w = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hw with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact hP false false false (by simp [roundPlace, sgn]; omega)
    · exact hP false false true (by simp [roundPlace, sgn]; omega)
    · exact hP false true false (by simp [roundPlace, sgn]; omega)
    · exact hP false true true (by simp [roundPlace, sgn]; omega)
    · exact hP true false false (by simp [roundPlace, sgn]; omega)
    · exact hP true false true (by simp [roundPlace, sgn]; omega)
    · exact hP true true false (by simp [roundPlace, sgn]; omega)
    · exact hP true true true (by simp [roundPlace, sgn]; omega)
  apply a_round_of_ticks_reads_eight_places <;> simp only [onlyAt] <;> refine if_neg ?_ <;>
    simp only [ahead, behind, sub_eq_add_neg] <;>
    first
    | exact k (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
    | exact k (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
    | exact k (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    | exact k (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
    | exact k 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
    | exact k 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)
    | exact k 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    | exact k 1 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- 7. The eight moves sum to the relay three times. -/
theorem the_eight_moves_sum_to_the_relay_three_times (q : Num4) :
    sumMoves (fun _ _ _ => 1) q = relay (relay (relay q)) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sumMoves, bsum, roundMove, partOn, relay, Num4.mk.injEq]
  omega

/-- 8. Weighed by their side along the first axis, the moves sum to `sigZ` after the relay three times. -/
theorem along_the_first_axis_the_moves_weighed_by_their_side_are_sigZ_after_the_relay_three_times (q : Num4) :
    sumMoves (fun sx _ _ => sgn sx) q = relay (relay (relay (sigZ q))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sumMoves, bsum, roundMove, partOn, relay, sgn, sigZ, Num4.mk.injEq, if_true, if_false,
    Bool.false_eq_true]
  omega

/-- 9. Along the second axis, to `sigYn` after the relay three times. -/
theorem along_the_second_axis_the_moves_weighed_by_their_side_are_sigYn_after_the_relay_three_times (q : Num4) :
    sumMoves (fun _ sy _ => sgn sy) q = relay (relay (relay (sigYn q))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sumMoves, bsum, roundMove, partOn, relay, sgn, sigYn, Num4.mk.injEq, if_true, if_false,
    Bool.false_eq_true]
  omega

/-- 10. Along the third axis, to `sigX` after the relay three times. -/
theorem along_the_third_axis_the_moves_weighed_by_their_side_are_sigX_after_the_relay_three_times (q : Num4) :
    sumMoves (fun _ _ sz => sgn sz) q = relay (relay (relay (sigX q))) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sumMoves, bsum, roundMove, partOn, relay, sgn, sigX, Num4.mk.injEq, if_true, if_false,
    Bool.false_eq_true]
  omega

/-- 11. Each of the three maps, done twice, is nothing done. -/
theorem each_of_the_three_maps_done_twice_is_nothing_done (q : Num4) :
    sigZ (sigZ q) = q ∧ sigYn (sigYn q) = q ∧ sigX (sigX q) = q := by
  obtain ⟨r, x, y, z⟩ := q
  simp [sigZ, sigYn, sigX]

/-- 11. Any two of them, taken in either order, differ by a sign. -/
theorem any_two_of_the_three_maps_taken_in_either_order_differ_by_a_sign (q : Num4) :
    sigZ (sigYn q) = scaleN (-1) (sigYn (sigZ q)) ∧ sigYn (sigX q) = scaleN (-1) (sigX (sigYn q)) ∧
      sigX (sigZ q) = scaleN (-1) (sigZ (sigX q)) := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigZ, sigYn, sigX, scaleN, Num4.mk.injEq]
  omega

/-- 12. **The three maps one after another are the knock.** -/
theorem the_three_maps_one_after_another_are_the_knock (q : Num4) :
    sigZ (sigYn (sigX q)) = APFSib.Links.iTurn q := by
  rw [the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp [sigZ, sigYn, sigX]

/-- 13. Each move leaves one part only. -/
theorem each_move_keeps_one_part (sx sy sz : Bool) (q : Num4) :
    partOn sx (roundMove sx sy sz q) = roundMove sx sy sz q := by
  cases sx <;> simp [roundMove, partOn]

/-- 13. Each move carries a unit on either part to weight one. -/
theorem each_move_carries_a_unit_on_either_part_to_weight_one (sx sy sz : Bool) :
    weight (roundMove sx sy sz ⟨1, 0, 0, 0⟩) = 1 ∧ weight (roundMove sx sy sz ⟨0, 0, 1, 0⟩) = 1 := by
  cases sx <;> cases sy <;> cases sz <;> decide

/-- 14. The eight moves together carry eight times the weight. -/
theorem the_eight_moves_carry_eight_times_the_weight (q : Num4) :
    (bsum fun sx => bsum fun sy => bsum fun sz => weight (roundMove sx sy sz q)) = 8 * weight q := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [bsum, weight, roundMove, partOn, relay]
  ring

end APFOne.RoundWalk
