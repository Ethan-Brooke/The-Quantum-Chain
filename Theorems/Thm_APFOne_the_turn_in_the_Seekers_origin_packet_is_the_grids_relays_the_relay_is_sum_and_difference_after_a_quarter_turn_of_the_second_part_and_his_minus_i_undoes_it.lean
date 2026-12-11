/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_the_turn_in_the_Seekers_origin_packet_is_the_grids_relays_the_relay_is_sum_and_difference_after_a_quarter_turn_of_the_second_part_and_his_minus_i_undoes_it
title: The quarter turn in the Seeker's origin packet is the grid's relay's. The relay is the plain sum and
 difference after a quarter turn of the second part, and his minus i on the second input undoes that turn. With
 the plain relay the same cancellation asks for no turn. A relay that treats its two inputs alike and splits
 evenly must turn a quarter (Stokes), and the grid's relay does treat its two parts alike once its second
 output is turned back a quarter; the plain relay does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 13:56 Pacific: "Also see new work from seeker on
 the origin of the turn and other updates". A direction; not a ruling. The Seeker's origin packet of 7 December
 (MSG 011; RESULT.md, "Why a quarter turn appears"; OriginGeometry.dark and OriginControls.phaseForced, read
 here and not built). APFPaper6.MarkWorld.relay and SideOpen as typed (Def_APFPaper6_MarkAndMaking); weight as
 typed (Def_APFPaper6_TurnRule3). On general knowledge: Stokes' relations for a lossless symmetric beam
 splitter (G. G. Stokes, 1849), under which the reflected and transmitted amplitudes differ by a quarter turn.
status: Every statement is about the SUPPLIED relay and two typing choices of this seat. Nothing is derived from
 the inputs. Statement 6 is about whole numbers and names no world.
statement: in words. A way's number has two parts, Gaussian integers a and b.
 1. The grid's relay is the plain relay after a quarter turn of the second part: a + i b and a - i b are the
    sum and difference of a and i b.
 2. The quarter turn of the second part, done twice, negates it.
 3. The Seeker's input, a = u and b = -i v, goes through the relay to the plain sum and difference u + v and
    u - v. The quarter turn of -i v is v. So the two relays give one comparison: the relay on (u, -i v) is the
    plain relay on (u, v).
 4. The core of his phaseForced, said of the relay alone: with a = -v, the relay's first part is nought exactly
    when b = -i v.
 5. With the plain relay the same demand, that the first part be nought when a = -v, asks for b = v: no turn.
    Both relays double a number's weight, so keeping weight does not choose between them.
 6. For whole numbers a, b, c, d with a^2 + b^2 not nought: if t = a + i b and r = c + i d have one weight and
    the two columns of the symmetric two-port with t on its diagonal and r off it are orthogonal, then r is
    i t or -i t. A two-port that treats its two inputs alike and splits evenly turns a quarter between them.
 7. The grid's relay, with its second output turned a quarter, treats its two parts alike: exchanging the two
    parts before it exchanges the two outputs after it. Its matrix is then t = 1 on the diagonal and r = i off
    it, the form of statement 6.
 8. The plain relay does not: exchanging its two parts negates its second output.
note: What this shows is where the turn sits in the Seeker's construction: in the relay, which the grid
 supplies, and his -i undoes it. It does not show where the relay's turn comes from. Statements 6 to 8 name
 one sentence that would force a turn: that exchanging a way's two parts exchange the relay's outputs. The
 grid's relay meets it up to a quarter turn on its second output; the plain relay does not. Whether that
 sentence is a fact of any world on file is not shown, and nothing here proposes it as an input. Beside the chain, not under it. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ThePlainRelaySumAndDifferenceAndAQuarterTurnOfAWaysSecondPart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOne.TheTurnInTheRelay

open APFPaper6.TurnRule3

/-- 1. The grid's relay is the plain relay after a quarter turn of the second part. -/
theorem the_relay_is_the_plain_relay_after_a_quarter_turn_of_the_second_part (q : Num4) :
    APFPaper6.MarkWorld.relay q = plainRelay (turnSecond q) := by
  apply Num4.ext <;> simp only [APFPaper6.MarkWorld.relay, plainRelay, turnSecond] <;> ring

/-- 2. The quarter turn of the second part, done twice, negates it. -/
theorem the_turn_twice_negates_the_second_part (q : Num4) :
    turnSecond (turnSecond q) = ⟨q.r, q.x, -q.y, -q.z⟩ := by
  apply Num4.ext <;> simp [turnSecond]

/-- 3. The Seeker's input `(u, -i v)` goes through the relay to `u + v` and `u - v`. -/
theorem the_seekers_input_goes_to_the_plain_sum_and_difference (u v : ℤ) :
    APFPaper6.MarkWorld.relay ⟨u, 0, 0, -v⟩ = ⟨u + v, 0, u - v, 0⟩ := by
  apply Num4.ext <;> simp only [APFPaper6.MarkWorld.relay] <;> ring

/-- 3. The quarter turn of `-i v` is `v`. -/
theorem the_turn_of_minus_i_v_is_v (u v : ℤ) : turnSecond ⟨u, 0, 0, -v⟩ = ⟨u, 0, v, 0⟩ := by
  apply Num4.ext <;> simp [turnSecond]

/-- 3. The two relays give one comparison. -/
theorem the_relay_on_u_and_minus_i_v_is_the_plain_relay_on_u_and_v (u v : ℤ) :
    APFPaper6.MarkWorld.relay ⟨u, 0, 0, -v⟩ = plainRelay ⟨u, 0, v, 0⟩ := by
  rw [the_relay_is_the_plain_relay_after_a_quarter_turn_of_the_second_part, the_turn_of_minus_i_v_is_v]

/-- 4. With `a = -v`, the relay's first part is nought exactly when `b = -i v`. -/
theorem the_relay_asks_for_minus_i_v (v b1 b2 : ℤ) :
    ¬ APFPaper6.MarkWorld.SideOpen true (APFPaper6.MarkWorld.relay ⟨-v, 0, b1, b2⟩) ↔
      b1 = 0 ∧ b2 = -v := by
  simp only [APFPaper6.MarkWorld.SideOpen, APFPaper6.MarkWorld.relay]
  omega

/-- 5. With the plain relay the same demand asks for `b = v`: no turn. -/
theorem the_plain_relay_asks_for_v (v b1 b2 : ℤ) :
    ¬ APFPaper6.MarkWorld.SideOpen true (plainRelay ⟨-v, 0, b1, b2⟩) ↔ b1 = v ∧ b2 = 0 := by
  simp only [APFPaper6.MarkWorld.SideOpen, plainRelay]
  omega

/-- 5. The relay doubles a number's weight. -/
theorem the_relay_doubles_the_weight (q : Num4) :
    weight (APFPaper6.MarkWorld.relay q) = 2 * weight q := by
  simp only [weight, APFPaper6.MarkWorld.relay]
  ring

/-- 5. The plain relay doubles a number's weight. -/
theorem the_plain_relay_doubles_the_weight (q : Num4) : weight (plainRelay q) = 2 * weight q := by
  simp only [weight, plainRelay]
  ring

/-- 6. A two-port that treats its two inputs alike and splits evenly turns a quarter between them:
`t = a + i b`, `r = c + i d` of one weight, with the columns of `[[t, r], [r, t]]` orthogonal, give
`r = i t` or `r = -i t`. -/
theorem a_two_port_that_treats_its_inputs_alike_and_splits_evenly_turns_a_quarter
    (a b c d : ℤ) (h0 : a ^ 2 + b ^ 2 ≠ 0) (heven : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (horth : a * c + b * d = 0) :
    (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  have hid : (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
    have e : (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
    rw [horth, ← heven] at e
    linear_combination e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hid with h2 | h2
  · left
    constructor
    · apply mul_right_cancel₀ h0
      linear_combination a * horth - b * h2
    · apply mul_right_cancel₀ h0
      linear_combination b * horth + a * h2
  · right
    constructor
    · apply mul_right_cancel₀ h0
      linear_combination a * horth - b * h2
    · apply mul_right_cancel₀ h0
      linear_combination b * horth + a * h2

/-- 7. The grid's relay, with its second output turned a quarter, treats its two parts alike. -/
theorem the_relay_with_its_second_output_turned_treats_its_two_parts_alike (q : Num4) :
    turnSecond (APFPaper6.MarkWorld.relay (swapParts q)) =
      swapParts (turnSecond (APFPaper6.MarkWorld.relay q)) := by
  apply Num4.ext <;> simp only [APFPaper6.MarkWorld.relay, turnSecond, swapParts] <;> ring

/-- 8. Exchanging the plain relay's two parts negates its second output. -/
theorem exchanging_the_plain_relays_parts_negates_its_second_output (q : Num4) :
    plainRelay (swapParts q) = turnSecond (turnSecond (plainRelay q)) := by
  apply Num4.ext <;> simp only [plainRelay, turnSecond, swapParts] <;> ring

end APFOne.TheTurnInTheRelay
