/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_count_from_the_tree_a_frame_of_quarter_turns_alike_at_every_place_whose_round_comes_to_rest_is_the_turn_by_the_count_or_none
title: The count from the tree: a frame of quarter turns alike at every place, whose round comes to rest, is the turn
 by the count or none
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 09:48 Pacific: "Let's derive the last piece", the last piece being that
 the sign by the count is read from the count (Sib 524's condition (ii)). Used: the grid's tick (tickField, ahead,
 behind), pass 754's round, moves and lone-start theorem, and pass 755's turn by the knock taken n times (turnBy),
 turns adding, each move going with a turn, and the sum of the moves turned by their count.
status: RESEARCH, record 196. Not of record.
statement: in words. A frame is a turn at each place, by the knock taken some number of times (a quarter turn).
 1. A frame that, along each axis, changes by the same amount from every place to the next, is the turn at the
    origin plus three rates times the three coordinates (modulo four).
 2. The moves turned by the rates depend on the rates only modulo four.
 3, 4. The round of a still field read in a frame turning at fixed rates comes to rest up to a common turn exactly
    when the three rates have one parity.
 5. A tick read in a frame turned at each place brings each part turned by the frame here less the frame at the
    place it came from; so the tick reads alike at every place exactly when those differences do (the condition
    of 1).
 6. In a frame turning at fixed rates, a round from a lone start reads, at each body diagonal, the move turned by
    the rates times the diagonal's sides: the sum of 3 and 4 is the round of a still field in that frame.
 7. With rates (1, 1, 1), the turn by the count, that sum is pass 755's sum of the turned moves, whose walk is the
    other hand.
 8. So a frame alike at every place whose round comes to rest is the turn by the count or no turn, each up to a
    half turn read from the coordinates.
 9. On one walk it is the count taken some number of times plus a constant, the number of the rates' parity: odd
    (the count or the count reversed, the other hand) or even (none or the half turn by the count, the same hand).
note: What it means. Sib 524 derived the sign by the count from three conditions, the second of which, that the sign
 is read from the count, was a reading. Here it comes from what the relay was already derived from (Sib 519 to 521):
 a frame of quarter turns in which the walk is the same walk at every place (1, 5) and in which a still field comes
 to rest (3, 4). By 9, on each walk such a frame is a multiple of the count; the frame that makes the other hand is
 an odd multiple, the count or its reverse, and the real part of either turn is the same sign by the count, + + - -
 up to a shift (Sib 524). By script (frames_of_quarter_turns.py, in this packet), even allowing any quarter turn per
 move rather than a frame, of all 16,384 turnings (up to a common turn) exactly two are lossless and at rest a
 multiple of one: none, and the turn by the count, which has the other hand. WHAT IT DOES NOT SHOW. That the hold
 must use a frame at all, or that the step is a word of the world; anything about masses. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEightMovesTurnedByAFrameThatTurnsAtFixedRatesAlongTheThreeAxesAndTheirComingToRestUpToACommonTurn
import Theorems.Thm_APFOne_the_round_formalized_three_one_axis_steps_after_the_eighth_turn_the_relay_turns_the_three_maps_round_and_a_turn_at_each_place_by_its_count_gives_the_walk_of_the_other_hand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFOne.RoundWalk APFSib.FrameRates

namespace APFSib.CountFromTheTree

/-- 1. **A frame alike at every place turns at fixed rates.** If, along each axis, a frame of quarter turns
changes by the same amount from every place to the next, it is the turn at the origin plus the three rates times the
three coordinates. -/
theorem a_frame_that_changes_alike_from_every_place_to_the_next_turns_at_fixed_rates (τ : V3 → ZMod 4)
    (a0 a1 a2 : ZMod 4) (h0 : ∀ p, τ (ahead 0 p) = τ p + a0) (h1 : ∀ p, τ (ahead 1 p) = τ p + a1)
    (h2 : ∀ p, τ (ahead 2 p) = τ p + a2) (p : V3) :
    τ p = τ ⟨0, 0, 0⟩ + a0 * (p.x : ZMod 4) + a1 * (p.y : ZMod 4) + a2 * (p.z : ZMod 4) := by
  have sx : ∀ x y z : ℤ, τ ⟨x, y, z⟩ = τ ⟨0, y, z⟩ + a0 * (x : ZMod 4) := by
    intro x y z
    induction x using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have e := h0 ⟨n, y, z⟩
      simp only [ahead] at e
      rw [e, ih]; push_cast; ring
    | pred n ih =>
      have e := h0 ⟨-(n : ℤ) - 1, y, z⟩
      simp only [ahead, sub_add_cancel] at e
      rw [ih] at e
      push_cast at e ⊢
      linear_combination -e
  have sy : ∀ y z : ℤ, τ ⟨0, y, z⟩ = τ ⟨0, 0, z⟩ + a1 * (y : ZMod 4) := by
    intro y z
    induction y using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have e := h1 ⟨0, n, z⟩
      simp only [ahead] at e
      rw [e, ih]; push_cast; ring
    | pred n ih =>
      have e := h1 ⟨0, -(n : ℤ) - 1, z⟩
      simp only [ahead, sub_add_cancel] at e
      rw [ih] at e
      push_cast at e ⊢
      linear_combination -e
  have sz : ∀ z : ℤ, τ ⟨0, 0, z⟩ = τ ⟨0, 0, 0⟩ + a2 * (z : ZMod 4) := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have e := h2 ⟨0, 0, n⟩
      simp only [ahead] at e
      rw [e, ih]; push_cast; ring
    | pred n ih =>
      have e := h2 ⟨0, 0, -(n : ℤ) - 1⟩
      simp only [ahead, sub_add_cancel] at e
      rw [ih] at e
      push_cast at e ⊢
      linear_combination -e
  obtain ⟨x, y, z⟩ := p
  rw [sx, sy, sz]; ring

/-- A turn depends only on its count of knocks modulo four. -/
theorem turnBy_congr (n m : ℤ) (h : n % 4 = m % 4) (q : Num4) : turnBy n q = turnBy m q := by
  unfold turnBy; rw [h]

/-- 2. The moves turned by the rates depend on the rates only modulo four. -/
theorem the_turned_moves_depend_on_the_rates_modulo_four (a0 a1 a2 : ℤ) (q : Num4) :
    rateTurnedSum a0 a1 a2 q = rateTurnedSum (a0 % 4) (a1 % 4) (a2 % 4) q := by
  have k : ∀ sx sy sz : Bool, turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) =
      turnBy (a0 % 4 * sgn sx + a1 % 4 * sgn sy + a2 % 4 * sgn sz) := by
    intro sx sy sz; funext w
    apply turnBy_congr
    cases sx <;> cases sy <;> cases sz <;> simp only [sgn, if_true, if_false, Bool.false_eq_true] <;> omega
  simp only [rateTurnedSum, k]

/-- Coming to rest, read off the two units. -/
theorem comes_to_rest_iff (a0 a1 a2 : ℤ) :
    ComesToRestUpToATurn a0 a1 a2 ↔
      ((rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).y = 0 ∧ (rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).z = 0 ∧
       (rateTurnedSum a0 a1 a2 ⟨0, 0, 1, 0⟩).r = 0 ∧ (rateTurnedSum a0 a1 a2 ⟨0, 0, 1, 0⟩).x = 0 ∧
       (rateTurnedSum a0 a1 a2 ⟨0, 0, 1, 0⟩).y = (rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).r ∧
       (rateTurnedSum a0 a1 a2 ⟨0, 0, 1, 0⟩).z = (rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).x) := by
  constructor
  · rintro ⟨u, v, h1, h2⟩
    rw [h1, h2]; simp
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    refine ⟨(rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).r, (rateTurnedSum a0 a1 a2 ⟨1, 0, 0, 0⟩).x, ?_, ?_⟩
    · ext <;> simp [e1, e2]
    · ext <;> simp [e3, e4, e5, e6]

/-- 3. **Which rates bring the round to rest.** For rates 0 to 3, the eight turned moves come to rest up to a
common turn exactly when the three rates have one parity. -/
theorem for_rates_below_four_the_round_comes_to_rest_exactly_when_the_rates_share_a_parity
    (r0 r1 r2 : ℤ) (h0 : 0 ≤ r0 ∧ r0 < 4) (h1 : 0 ≤ r1 ∧ r1 < 4) (h2 : 0 ≤ r2 ∧ r2 < 4) :
    ComesToRestUpToATurn r0 r1 r2 ↔ (r0 % 2 = r1 % 2 ∧ r1 % 2 = r2 % 2) := by
  rw [comes_to_rest_iff]
  obtain ⟨h0a, h0b⟩ := h0
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  interval_cases r0 <;> interval_cases r1 <;> interval_cases r2 <;> decide

/-- 4. **For any rates:** the round in a frame turning at fixed rates comes to rest exactly when the three rates
have one parity. -/
theorem the_round_in_a_frame_turning_at_fixed_rates_comes_to_rest_exactly_when_the_rates_share_a_parity
    (a0 a1 a2 : ℤ) :
    ComesToRestUpToATurn a0 a1 a2 ↔ (a0 % 2 = a1 % 2 ∧ a1 % 2 = a2 % 2) := by
  have e : ComesToRestUpToATurn a0 a1 a2 ↔ ComesToRestUpToATurn (a0 % 4) (a1 % 4) (a2 % 4) := by
    unfold ComesToRestUpToATurn
    simp only [← the_turned_moves_depend_on_the_rates_modulo_four]
  rw [e, for_rates_below_four_the_round_comes_to_rest_exactly_when_the_rates_share_a_parity _ _ _
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  omega

/-- A turn, written out by its count of knocks modulo four. -/
theorem turnBy_explicit (n : ℤ) (q : Num4) :
    turnBy n q = if n % 4 = 0 then q else if n % 4 = 1 then ⟨-q.x, q.r, -q.z, q.y⟩
      else if n % 4 = 2 then ⟨-q.r, -q.x, -q.y, -q.z⟩ else ⟨q.x, -q.r, q.z, -q.y⟩ := by
  unfold turnBy
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
    simp [h, Function.iterate_succ_apply', the_common_knock]

/-- A turn acts on each part alone. -/
theorem a_turn_acts_on_each_part_alone (n : ℤ) (A B : Num4) :
    turnBy n ⟨A.r, A.x, B.y, B.z⟩ = ⟨(turnBy n A).r, (turnBy n A).x, (turnBy n B).y, (turnBy n B).z⟩ := by
  rw [turnBy_explicit, turnBy_explicit n A, turnBy_explicit n B]
  split_ifs <;> rfl

/-- The relay goes with any turn. -/
theorem the_relay_goes_with_a_turn (n : ℤ) (q : Num4) : relay (turnBy n q) = turnBy n (relay q) := by
  rw [turnBy_explicit, turnBy_explicit n (relay q)]
  obtain ⟨r, x, y, z⟩ := q
  split_ifs <;> simp only [relay, Num4.mk.injEq] <;> omega

/-- 5. **A tick read in a turned frame.** Read in a frame turned at each place by τ, a tick along an axis brings
the part on the heading with the axis from the place behind, turned by τ here less τ there, and the other part from
the place ahead, turned by τ here less τ there. So the tick reads alike at every place exactly when those
differences are the same at every place. -/
theorem a_tick_read_in_a_frame_turned_at_each_place (τ : V3 → ℤ) (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    turnBy (τ p) (tickField k (fun q => turnBy (-τ q) (ψ q)) p) =
      ⟨(turnBy (τ p - τ (behind k p)) (relay (ψ (behind k p)))).r,
        (turnBy (τ p - τ (behind k p)) (relay (ψ (behind k p)))).x,
        (turnBy (τ p - τ (ahead k p)) (relay (ψ (ahead k p)))).y,
        (turnBy (τ p - τ (ahead k p)) (relay (ψ (ahead k p)))).z⟩ := by
  simp only [tickField, the_relay_goes_with_a_turn]
  rw [a_turn_acts_on_each_part_alone, ← turnBy_add, ← turnBy_add, sub_eq_add_neg, sub_eq_add_neg]

/-- 6. **The round from a lone start, in a frame turning at fixed rates.** If τ is c plus the rates times the
coordinates, a round of ticks from a lone start reads, at each body diagonal, the move turned by the rates times the
diagonal's sides. So rateTurnedSum is the round of a still field in that frame. -/
theorem in_a_frame_turning_at_fixed_rates_a_round_from_a_lone_start_reads_the_moves_turned_by_the_rates
    (τ : V3 → ℤ) (c a0 a1 a2 : ℤ) (hτ : ∀ p : V3, τ p = c + a0 * p.x + a1 * p.y + a2 * p.z)
    (p0 : V3) (q : Num4) (sx sy sz : Bool) :
    turnBy (τ (roundPlace sx sy sz p0)) (roundTicks (onlyAt p0 q) (roundPlace sx sy sz p0)) =
      turnBy (a0 * sgn sx + a1 * sgn sy + a2 * sgn sz) (roundMove sx sy sz (turnBy (τ p0) q)) := by
  rw [a_round_of_ticks_from_a_lone_start_reads_each_move_at_its_body_diagonal, each_move_goes_with_a_turn,
    ← turnBy_add]
  congr 1
  rw [hτ, hτ]
  simp only [roundPlace]
  ring

/-- 7. **With rates (1, 1, 1), the turn by the count, this is pass 755's sum of the turned moves**, whose walk is
the other hand. -/
theorem with_rates_one_one_one_the_turned_moves_are_pass_755s (q : Num4) :
    rateTurnedSum 1 1 1 q = sumTurned (fun _ _ _ => 1) q := by
  simp only [rateTurnedSum, sumTurned, turnedMove, one_mul]

/-- 8. **The count from the tree.** A frame of quarter turns that changes alike from every place to the next along
each axis, and in which a round of a still field comes to rest up to a common turn, is the turn by the count or no
turn, each up to a half turn read from the coordinates. -/
theorem a_frame_alike_at_every_place_whose_round_comes_to_rest_is_the_turn_by_the_count_or_none
    (τ : V3 → ZMod 4) (a0 a1 a2 : ℤ) (h0 : ∀ p, τ (ahead 0 p) = τ p + a0) (h1 : ∀ p, τ (ahead 1 p) = τ p + a1)
    (h2 : ∀ p, τ (ahead 2 p) = τ p + a2) (hr : ComesToRestUpToATurn a0 a1 a2) :
    ∃ b0 b1 b2 : ℤ,
      (∀ p : V3, τ p = τ ⟨0, 0, 0⟩ + 2 * ((b0 * p.x + b1 * p.y + b2 * p.z : ℤ) : ZMod 4)) ∨
      (∀ p : V3, τ p = τ ⟨0, 0, 0⟩ + ((placeCount p : ℤ) : ZMod 4) +
        2 * ((b0 * p.x + b1 * p.y + b2 * p.z : ℤ) : ZMod 4)) := by
  have hp := (the_round_in_a_frame_turning_at_fixed_rates_comes_to_rest_exactly_when_the_rates_share_a_parity
    a0 a1 a2).1 hr
  have lin := a_frame_that_changes_alike_from_every_place_to_the_next_turns_at_fixed_rates τ a0 a1 a2 h0 h1 h2
  refine ⟨a0 / 2, a1 / 2, a2 / 2, ?_⟩
  rcases Int.emod_two_eq_zero_or_one a0 with e | e
  · left
    intro p
    have e0 : a0 = 2 * (a0 / 2) := by omega
    have e1 : a1 = 2 * (a1 / 2) := by omega
    have e2 : a2 = 2 * (a2 / 2) := by omega
    rw [lin p]
    conv_lhs => rw [e0, e1, e2]
    push_cast; ring
  · right
    intro p
    have e0 : a0 = 1 + 2 * (a0 / 2) := by omega
    have e1 : a1 = 1 + 2 * (a1 / 2) := by omega
    have e2 : a2 = 1 + 2 * (a2 / 2) := by omega
    rw [lin p]
    conv_lhs => rw [e0, e1, e2]
    simp only [placeCount]
    push_cast; ring

/-- 9. **On one walk, the frame is the count taken some number of times.** On the walk of the places with
x - y = u and y - z = v modulo two, a frame of quarter turns that changes alike from every place to the next and in
which the round of a still field comes to rest up to a common turn is the count taken ε times plus a constant, with
ε of the rates' parity: odd (the count or the count reversed, the other hand) or even (no turn or the half turn by
the count, the same hand). -/
theorem on_one_walk_a_frame_alike_at_every_place_whose_round_comes_to_rest_is_the_count_taken_some_number_of_times
    (τ : V3 → ZMod 4) (a0 a1 a2 : ℤ) (h0 : ∀ p, τ (ahead 0 p) = τ p + a0) (h1 : ∀ p, τ (ahead 1 p) = τ p + a1)
    (h2 : ∀ p, τ (ahead 2 p) = τ p + a2) (hr : ComesToRestUpToATurn a0 a1 a2) (u v : ℤ) :
    ∃ ε : ℤ, ∃ c : ZMod 4, ε % 2 = a0 % 2 ∧ ∀ x j l : ℤ,
      τ ⟨x, x - u - 2 * j, x - u - 2 * j - v - 2 * l⟩ =
        (ε : ZMod 4) * ((placeCount ⟨x, x - u - 2 * j, x - u - 2 * j - v - 2 * l⟩ : ℤ) : ZMod 4) + c := by
  have hp := (the_round_in_a_frame_turning_at_fixed_rates_comes_to_rest_exactly_when_the_rates_share_a_parity
    a0 a1 a2).1 hr
  have lin := a_frame_that_changes_alike_from_every_place_to_the_next_turns_at_fixed_rates τ a0 a1 a2 h0 h1 h2
  obtain ⟨m, ha⟩ : ∃ m, a1 + a2 = 2 * m := ⟨(a1 + a2) / 2, by omega⟩
  obtain ⟨m', hb⟩ : ∃ m', a2 + (a0 + a1 + a2) = 2 * m' := ⟨(a2 + (a0 + a1 + a2)) / 2, by omega⟩
  refine ⟨-(a0 + a1 + a2), τ ⟨0, 0, 0⟩ + ((-a1 * u - a2 * u - a2 * v - 2 * (a0 + a1 + a2) * u
      - (a0 + a1 + a2) * v : ℤ) : ZMod 4), by omega, fun x j l => ?_⟩
  rw [lin]
  simp only [placeCount]
  have key : a0 * x + a1 * (x - u - 2 * j) + a2 * (x - u - 2 * j - v - 2 * l) =
      -(a0 + a1 + a2) * (x + (x - u - 2 * j) + (x - u - 2 * j - v - 2 * l)) +
        (-a1 * u - a2 * u - a2 * v - 2 * (a0 + a1 + a2) * u - (a0 + a1 + a2) * v) +
        4 * ((a0 + a1 + a2) * x - m * j - (a0 + a1 + a2) * j - m' * l) := by
    linear_combination (-2 * j) * ha + (-2 * l) * hb
  have kc := congrArg (fun n : ℤ => (n : ZMod 4)) key
  push_cast at kc ⊢
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4, zero_mul, add_zero] at kc
  linear_combination kc

end APFSib.CountFromTheTree
