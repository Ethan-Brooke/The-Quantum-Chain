/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_the_light_clock_assembled_two_clocks_meet_bright_or_dark_a_knock_on_one_puts_them_a_quarter_turn_apart_and_only_the_relative_turn_is_seen
title: The light clock assembled; two clocks meet bright or dark; a knock on one puts them a quarter turn apart; and
 only the relative turn is seen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 14:55 (see the definitions file): tie the clock in with the work on
 perturbations and interference. Row 441 (statements 6 and 7: where two runs meet their relative turn is read; runs
 that agree weigh twice what runs a quarter turn apart weigh); Sib 603 (two odd loops cancel; the outer frame sees
 only the sum); the predictor packet's quarter-turn ring read as chain numbers.
status: theorems on supplied definitions. Item 11 of the definitions, rest j read as the pair turned j quarter
 turns, is a dictionary; item 1 below shows it carries the knock to a quarter turn and the exchange to a half turn.
statement: in words. u a pair.
 1. (the_reading_carries_the_knock_to_a_quarter_turn_and_the_exchange_to_a_half_turn)
 2. (where_two_rests_meet) Rests i and j read as pairs meet at four times the weight when i = j, nought when they are
    two apart, twice when one apart.
 3. (a_common_turn_is_not_seen) Turning both by the same count leaves the meeting weight: only the relative turn is
    read.
 4. (two_half_turns_cancel) Two exchanges are none, read as two half turns making a whole.
 5. (the_exchanged_rest) A rest exchanged d times is the rest two on when d is odd, itself when even.
 6. (two_clocks_meet_bright_or_dark) Two clocks of L1 and L2 ticks between arrivals, from one rest: at every time they
    meet at four times the weight or at nought, never between, by whether their arrivals so far agree in parity.
 7. (a_knock_on_one_clock_puts_the_two_a_quarter_turn_apart) A clock and the same clock knocked at time s meet at
    twice the weight at every later time.
 8. (agreeing_clocks_weigh_twice_clocks_a_quarter_turn_apart) Row 441's relation on the clocks' readings.
 9. (the_light_clock) Along an axis, L steps: nothing reaches the far place before L ticks and the front arrives at L;
    the reply reaches the start L ticks later, none sooner, turned L quarter turns; and the clock with an exchange
    at each return, 2L ticks apart, crosses both signs at each return and is as it was after two.
note: What it shows: the clock's readings interfere as the grid's returned fronts do; a perturbation of one clock is
 seen only as a relative quarter turn; a common turn is not seen. What it does not show: that the occupant's rests
 are the grid's numbers (item 11 is a dictionary), that arrivals trigger exchanges in any world on file, or any
 calibration. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ALightClockTheFrontAlongAnAxisTheReplyTheExchangeAndTheRedrawOnK1sRingAndTheClocksRun
import Theorems.Thm_APFSib_at_one_step_a_tick_nothing_reaches_L_steps_before_L_ticks_the_front_along_an_axis_arrives_at_L_a_reply_returns_in_L_more_turned_a_quarter_turn_a_step_and_two_arms_interfere
import Theorems.Thm_APFSib_the_clock_crosses_both_signs_at_each_arrival_returns_after_two_is_held_at_every_tick_and_a_knock_between_arrivals_turns_it_a_quarter_turn_for_ever_after
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.LightClock

open LawsOfForm APFSib.Predictor APFSib.E4Ring
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridMotion
open APFPaper6.MarkWorld (relay)

/-- 1. The reading carries the knock to a quarter turn and the exchange to a half turn. -/
theorem the_reading_carries_the_knock_to_a_quarter_turn_and_the_exchange_to_a_half_turn (u : ℤ × ℤ) (j : Fin 4) :
    (knock (rest j) = rest (j + 1) ∧ phasePair u (j + 1) = turnPair (phasePair u j)) ∧
      (exchange (rest j) = rest (j + 2) ∧ phasePair u (j + 2) = turnPair (turnPair (phasePair u j))) := by
  refine ⟨⟨a_knock_takes_each_rest_one_on j, ?_⟩, ⟨the_exchange_takes_each_rest_two_on j, ?_⟩⟩ <;>
  · obtain ⟨a, b⟩ := u
    fin_cases j <;> simp [phasePair, turnPair]

/-- 2. Where two rests meet, read as pairs. -/
theorem where_two_rests_meet (u : ℤ × ℤ) (i j : Fin 4) :
    meet (phasePair u i) (phasePair u j) = (if i = j then 4 else if i + 2 = j then 0 else 2) * wt2 u := by
  obtain ⟨a, b⟩ := u
  fin_cases i <;> fin_cases j <;> simp [phasePair, turnPair, meet, wt2] <;> ring

/-- 3. A common turn is not seen. -/
theorem a_common_turn_is_not_seen (u : ℤ × ℤ) (i j k : Fin 4) :
    meet (phasePair u (i + k)) (phasePair u (j + k)) = meet (phasePair u i) (phasePair u j) := by
  rw [where_two_rests_meet, where_two_rests_meet]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- 4. Two exchanges are none: two half turns make a whole. -/
theorem two_half_turns_cancel (s : E4Ring.St) (u : ℤ × ℤ) (j : Fin 4) :
    exchange (exchange s) = s ∧ phasePair u (j + 2 + 2) = phasePair u j := by
  refine ⟨the_exchange_undoes_itself s, ?_⟩
  obtain ⟨a, b⟩ := u
  fin_cases j <;> simp [phasePair, turnPair]

/-- 5. A rest exchanged d times. -/
theorem the_exchanged_rest (d : ℕ) (j : Fin 4) :
    exchange^[d] (rest j) = rest (if d % 2 = 0 then j else j + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · rw [if_pos h, if_neg (by omega), the_exchange_takes_each_rest_two_on]
    · rw [if_neg (by omega), if_pos (by omega), the_exchange_takes_each_rest_two_on]
      congr 1
      fin_cases j <;> rfl

/-- 6. Two clocks from one rest meet bright or dark, never between. -/
theorem two_clocks_meet_bright_or_dark (u : ℤ × ℤ) (L1 L2 t : ℕ) (j : Fin 4) :
    ∃ i1 i2 : Fin 4, clockFrom L1 0 t (rest j) = rest i1 ∧ clockFrom L2 0 t (rest j) = rest i2 ∧
      meet (phasePair u i1) (phasePair u i2) = (if (t / L1) % 2 = (t / L2) % 2 then 4 else 0) * wt2 u := by
  refine ⟨_, _, by rw [the_clock_from_the_start, the_exchanged_rest], by rw [the_clock_from_the_start,
    the_exchanged_rest], ?_⟩
  rw [where_two_rests_meet]
  rcases Nat.mod_two_eq_zero_or_one (t / L1) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (t / L2) with h2 | h2 <;>
  simp only [h1, h2] <;> fin_cases j <;> simp

/-- 7. A clock and the same clock knocked at time s meet at twice the weight at every later time. -/
theorem a_knock_on_one_clock_puts_the_two_a_quarter_turn_apart (u : ℤ × ℤ) (L s n : ℕ) (j : Fin 4) :
    ∃ i : Fin 4, clockFrom L 0 (s + n) (rest j) = rest i ∧
      clockFrom L s n (knock (clockFrom L 0 s (rest j))) = rest (i + 1) ∧
      meet (phasePair u i) (phasePair u (i + 1)) = 2 * wt2 u := by
  obtain ⟨i, h1, h2⟩ := the_disturbed_and_the_undisturbed_clocks_differ_by_one_rest_at_every_later_time L s n j
  refine ⟨i, h1, h2, ?_⟩
  rw [where_two_rests_meet]
  fin_cases i <;> simp

/-- 8. Clocks that agree weigh twice clocks a quarter turn apart. -/
theorem agreeing_clocks_weigh_twice_clocks_a_quarter_turn_apart (u : ℤ × ℤ) (i : Fin 4) :
    meet (phasePair u i) (phasePair u i) = 2 * meet (phasePair u i) (phasePair u (i + 1)) := by
  rw [where_two_rests_meet, where_two_rests_meet]
  fin_cases i <;> simp <;> ring

/-- 9. The light clock assembled. -/
theorem the_light_clock (k : Fin 3) (c : V3) (q : Num4) (n : ℕ) (j : Fin 4) :
    let L := n + 1
    let P := stepsAhead k L c
    let a := ((relay q).r, (relay q).x)
    (∀ l : List (Fin 3), l.length < L → runTicks l (onlyAt c q) P = ⟨0, 0, 0, 0⟩) ∧
      runTicks (List.replicate L k) (onlyAt c q) P = withPart (relay q) ∧
      (∀ l : List (Fin 3), l.length < L → runTicks l (onlyAt P (ofAgainst a)) c = ⟨0, 0, 0, 0⟩) ∧
      runTicks (List.replicate L k) (onlyAt P (ofAgainst a)) c = ofAgainst (turnPair^[L] a) ∧
      (∀ t : ℕ, clockFrom (2 * L) 0 (t + 2 * L) (rest j) = exchange (clockFrom (2 * L) 0 t (rest j))) ∧
      (∀ t : ℕ, clockFrom (2 * L) 0 (t + 2 * (2 * L)) (rest j) = clockFrom (2 * L) 0 t (rest j)) := by
  intro L P a
  have r := a_round_trip_of_L_each_way_takes_2L_ticks_and_turns_the_pair_L_quarter_turns k c q n
  simp only at r
  rw [r.1] at r
  exact ⟨(the_front_arrives_no_sooner_and_no_later k c q n).1, the_front_along_an_axis_arrives_at_L_ticks k c q n,
    r.2.1, r.2.2, fun t => each_arrival_is_an_exchange _ t (by omega) j,
    fun t => the_clock_returns_after_two_arrivals _ t (by omega) j⟩

end APFSib.LightClock
