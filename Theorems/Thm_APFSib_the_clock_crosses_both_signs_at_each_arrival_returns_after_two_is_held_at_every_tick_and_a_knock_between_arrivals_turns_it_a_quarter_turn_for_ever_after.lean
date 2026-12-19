/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_the_clock_crosses_both_signs_at_each_arrival_returns_after_two_is_held_at_every_tick_and_a_knock_between_arrivals_turns_it_a_quarter_turn_for_ever_after
title: The clock crosses both signs at each arrival, returns after two, is held at every tick, and a knock between
 arrivals turns it a quarter turn for ever after
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 14:55 (see the definitions file): tie the clock in with the work on
 perturbations. Calls 5a to 5e (2 December): a perturbation is a step of the world other than the protocol's own; the
 ruling of 14 December 16:56: a held occupant, disturbed, is held again some finite time later (R214); the Seeker's
 303A: re-entry names a step and a reading, and its index counts applications of the step.
status: theorems on supplied definitions; the clock's schedule (an exchange after each tick ending at a multiple of L)
 is supplied.
statement: in words. L ticks between arrivals; rest j at the start.
 1. (the_clock_from_a_held_state) From any state an update keeps (every rest is one), at time s, after n ticks the
    clock is that state exchanged once for each arrival passed, (s + n)/L - s/L times.
 2. (the_clock_from_the_start, the_clock_stays_at_the_rests) From time 0 it is exchanged t/L times; started at a
    rest it is at a rest at every time.
 3. (each_arrival_is_an_exchange) L ticks later the clock is the exchange of what it was: both output signs crossed
    (L at least one).
 4. (the_clock_returns_after_two_arrivals) 2L ticks later it is as it was: the sign's re-entry has period two, so the
    clock's period is 2L ticks.
 5. (the_clock_is_held_at_every_tick) At every time it is at a rest, which an update keeps.
 6. (a_knock_between_arrivals_turns_the_clock_a_quarter_turn_for_ever_after) A knock at time s, a perturbation, and
    the clock run on: at every later time the clock is the undisturbed clock knocked, one rest on. It is held again
    at once, and keeps its period.
 7. (the_disturbed_and_the_undisturbed_clocks_differ_by_one_rest_at_every_later_time)
note: What it shows: the exchange, put at each arrival, makes the occupant's two signs a clock of period 2L; the
 clock is held at every tick; a perturbation (a knock) leaves it held and shifts it by a quarter turn of its phase,
 for ever. What it does not show: that arrivals trigger the exchange in any world on file (the schedule is
 supplied), a rate in seconds, or anything of the original B06 service. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_ALightClockTheFrontAlongAnAxisTheReplyTheExchangeAndTheRedrawOnK1sRingAndTheClocksRun
import Theorems.Thm_APFSib_on_K1s_ring_the_exchange_is_its_own_undoing_moves_with_both_moves_takes_each_rest_two_on_as_two_knocks_and_merges_no_futures_while_the_redraw_merges_150_and_148
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.LightClock

open LawsOfForm APFSib.Predictor APFSib.E4Ring

theorem div_le_div_add (s n L : ℕ) : s / L ≤ (s + n) / L := Nat.div_le_div_right (by omega)

theorem the_exchange_iterated_moves_with_an_update (d : ℕ) (x : E4Ring.St) :
    move true (exchange^[d] x) = exchange^[d] (move true x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← the_exchange_moves_with_both_moves, ih]

theorem the_exchange_iterated_moves_with_the_knock (d : ℕ) (x : E4Ring.St) :
    knock (exchange^[d] x) = exchange^[d] (knock x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← the_exchange_moves_with_the_knock, ih]

/-- 1. From any state an update keeps, at time s, after n ticks: exchanged once for each arrival passed. -/
theorem the_clock_from_a_held_state (L s n : ℕ) (x : E4Ring.St) (hx : move true x = x) :
    clockFrom L s n x = exchange^[(s + n) / L - s / L] x := by
  induction n with
  | zero => simp [clockFrom]
  | succ n ih =>
    rw [clockFrom, ih, clockStep, the_exchange_iterated_moves_with_an_update, hx]
    have hle := div_le_div_add s n L
    by_cases hd : L ∣ s + n + 1
    · rw [if_pos hd, ← Function.iterate_succ_apply' exchange]
      have e : (s + (n + 1)) / L = (s + n) / L + 1 := by
        rw [show s + (n + 1) = s + n + 1 by ring]; exact Nat.succ_div_of_dvd hd
      rw [e, show (s + n) / L + 1 - s / L = ((s + n) / L - s / L) + 1 by omega]
    · rw [if_neg hd]
      have e : (s + (n + 1)) / L = (s + n) / L := by
        rw [show s + (n + 1) = s + n + 1 by ring]; exact Nat.succ_div_of_not_dvd hd
      rw [e]

/-- 2. From time 0, at a rest. -/
theorem the_clock_from_the_start (L t : ℕ) (j : Fin 4) :
    clockFrom L 0 t (rest j) = exchange^[t / L] (rest j) := by
  rw [the_clock_from_a_held_state L 0 t _ (an_update_keeps_each_rest j)]; simp

theorem the_exchange_iterated_keeps_the_rests (d : ℕ) (j : Fin 4) : ∃ i : Fin 4, exchange^[d] (rest j) = rest i := by
  induction d with
  | zero => exact ⟨j, rfl⟩
  | succ d ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 2, by rw [Function.iterate_succ_apply', hi, the_exchange_takes_each_rest_two_on]⟩

/-- 2. Started at a rest the clock is at a rest at every time. -/
theorem the_clock_stays_at_the_rests (L t : ℕ) (j : Fin 4) : ∃ i : Fin 4, clockFrom L 0 t (rest j) = rest i := by
  rw [the_clock_from_the_start]; exact the_exchange_iterated_keeps_the_rests _ j

/-- 3. L ticks later the clock is the exchange of what it was. -/
theorem each_arrival_is_an_exchange (L t : ℕ) (hL : 0 < L) (j : Fin 4) :
    clockFrom L 0 (t + L) (rest j) = exchange (clockFrom L 0 t (rest j)) := by
  rw [the_clock_from_the_start, the_clock_from_the_start, Nat.add_div_right _ hL, Function.iterate_succ_apply']

/-- 3. So both output signs cross at each arrival. -/
theorem each_arrival_crosses_both_output_signs (L t : ℕ) (hL : 0 < L) (j : Fin 4) :
    (clockFrom L 0 (t + L) (rest j)).2 3 = !(clockFrom L 0 t (rest j)).2 3 ∧
      (clockFrom L 0 (t + L) (rest j)).2 7 = !(clockFrom L 0 t (rest j)).2 7 := by
  obtain ⟨i, hi⟩ := the_clock_stays_at_the_rests L t j
  rw [each_arrival_is_an_exchange L t hL, hi]
  exact the_exchange_crosses_both_output_signs_at_each_rest i

/-- 4. 2L ticks later it is as it was. -/
theorem the_clock_returns_after_two_arrivals (L t : ℕ) (hL : 0 < L) (j : Fin 4) :
    clockFrom L 0 (t + 2 * L) (rest j) = clockFrom L 0 t (rest j) := by
  rw [show t + 2 * L = t + L + L by ring, each_arrival_is_an_exchange L _ hL, each_arrival_is_an_exchange L _ hL,
    the_exchange_undoes_itself]

/-- 5. At every time the clock is at a rest, which an update keeps. -/
theorem the_clock_is_held_at_every_tick (L t : ℕ) (j : Fin 4) :
    ∃ i : Fin 4, clockFrom L 0 t (rest j) = rest i ∧ move true (rest i) = rest i := by
  obtain ⟨i, hi⟩ := the_clock_stays_at_the_rests L t j
  exact ⟨i, hi, an_update_keeps_each_rest i⟩

/-- 6. A knock at time s: at every later time the clock is the undisturbed clock knocked. -/
theorem a_knock_between_arrivals_turns_the_clock_a_quarter_turn_for_ever_after (L s n : ℕ) (j : Fin 4) :
    clockFrom L s n (knock (clockFrom L 0 s (rest j))) = knock (clockFrom L 0 (s + n) (rest j)) := by
  have hk : move true (knock (rest j)) = knock (rest j) := by
    rw [a_knock_takes_each_rest_one_on, an_update_keeps_each_rest]
  rw [the_clock_from_the_start, the_exchange_iterated_moves_with_the_knock,
    the_clock_from_a_held_state L s n _ (by rw [the_exchange_iterated_moves_with_an_update, hk]),
    ← Function.iterate_add_apply, the_clock_from_the_start, the_exchange_iterated_moves_with_the_knock]
  have hle := div_le_div_add s n L
  rw [show (s + n) / L - s / L + s / L = (s + n) / L by omega]

/-- 7. The disturbed and the undisturbed clocks differ by one rest at every later time. -/
theorem the_disturbed_and_the_undisturbed_clocks_differ_by_one_rest_at_every_later_time (L s n : ℕ) (j : Fin 4) :
    ∃ i : Fin 4, clockFrom L 0 (s + n) (rest j) = rest i ∧
      clockFrom L s n (knock (clockFrom L 0 s (rest j))) = rest (i + 1) := by
  obtain ⟨i, hi⟩ := the_clock_stays_at_the_rests L (s + n) j
  refine ⟨i, hi, ?_⟩
  rw [a_knock_between_arrivals_turns_the_clock_a_quarter_turn_for_ever_after, hi, a_knock_takes_each_rest_one_on]

end APFSib.LightClock
