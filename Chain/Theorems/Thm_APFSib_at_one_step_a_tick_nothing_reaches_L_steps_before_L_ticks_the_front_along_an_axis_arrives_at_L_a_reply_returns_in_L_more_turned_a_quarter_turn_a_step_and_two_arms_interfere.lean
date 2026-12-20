/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_at_one_step_a_tick_nothing_reaches_L_steps_before_L_ticks_the_front_along_an_axis_arrives_at_L_a_reply_returns_in_L_more_turned_a_quarter_turn_a_step_and_two_arms_interfere
title: At one step a tick nothing reaches L steps before L ticks; the front along an axis arrives at L; a reply
 returns in L more, turned a quarter turn a step; and two arms interfere
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 14:55 (see the definitions file). The speed limit is the grid motion of 8
 December (row of the builder's tree form, in_n_ticks_a_number_at_one_place_reaches_nothing_more_than_n_steps_away);
 the Seeker's 102 gives the same sharp front for the original flight along x + y + z.
status: theorems on the grid's tick at nought links (MarkGrid.tickField with its relay), supplied as in the grid
 motion file. The reply in 6 is supplied: the far place sends back, as a part against the axis, the pair that
 arrived with it. That the far place does so is not derived here.
statement: in words. A number held at one place c; k an axis.
 1. (nothing_arrives_before_L_ticks) After any ticks fewer than L, along any axes, the field is nought at the place L
    steps ahead of c along k. The same L steps behind.
 2. (the_front_along_an_axis_arrives_at_L_ticks) After L ticks along k (L at least one), the field at the place L
    steps ahead is the part with the axis of the relayed number: the front keeps its number at every step.
 3. (a_part_against_the_axis_turns_a_quarter_turn_a_step) A number at one place with its part against the axis
    reaches, after n + 1 ticks along k, the place n + 1 steps behind, as that part relayed and turned n quarter
    turns.
 4. (the_front_arrives_no_sooner_and_no_later) 1 and 2 together: along an axis the first arrival is at tick L.
 5. (back_and_forth) L steps behind L steps ahead is the start.
 6. (a_round_trip_of_L_each_way_takes_2L_ticks_and_turns_the_pair_L_quarter_turns) A reply of the arriving pair,
    sent back from L steps ahead, reaches c at L ticks more, and none of it sooner; it arrives turned L quarter turns.
 7. (four_quarter_turns_are_none, where_two_pairs_meet) The quarter turn of a pair taken four times is none. Where the
    pair turned m times meets the pair turned n times, the weight is four times the pair's when m and n agree modulo
    four, nought when they are two apart, and twice when one apart.
 8. (two_arms_interfere) Two arms of L1 and L2 steps, along any two axes, return the same arriving pair to c turned
    L1 and L2 quarter turns; where they meet the weight is as in 7. Arms equal modulo four meet at four times the
    weight, two apart cancel, one apart give twice: a fringe of period four steps in the difference of the arms.
 9. (agreeing_arms_weigh_twice_arms_a_quarter_turn_apart) So arms that agree weigh twice what arms one step apart
    weigh, row 441's relation on the grid's own numbers.
note: What it shows: the tree's tick has a speed limit of one step a tick that is reached along an axis, a round trip
 of L steps each way takes 2L ticks, and the returned front's number depends on L modulo four, so two arms
 interfere. What it does not show: that any place replies (6 supplies the reply), a length in metres, anything
 through the tube form's links, or isotropy (the box is a reach along each axis; the front moves along one axis).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ALightClockTheFrontAlongAnAxisTheReplyTheExchangeAndTheRedrawOnK1sRingAndTheClocksRun
import Theorems.Thm_APFOne_Sibs_grid_motion_at_nought_links_a_speed_limit_of_one_step_a_tick_the_back_tick_undoes_the_axes_alike_waves_and_their_dispersion_the_weights_flow_and_its_centres_velocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.LightClock

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridMotion
open APFPaper6.MarkWorld (relay)

theorem coord_stepsAhead (k : Fin 3) (n : ℕ) (c : V3) : coord k (stepsAhead k n c) = coord k c + n := by
  induction n with
  | zero => simp [stepsAhead]
  | succ n ih => rw [stepsAhead, coord_ahead, ih]; push_cast; ring

theorem coord_stepsBehind (k : Fin 3) (n : ℕ) (c : V3) : coord k (stepsBehind k n c) = coord k c - n := by
  induction n with
  | zero => simp [stepsBehind]
  | succ n ih => rw [stepsBehind, coord_behind, ih]; push_cast; ring

theorem inBox_coord (k : Fin 3) (c p : V3) (m : ℤ) (h : InBox c m p) :
    coord k c - m ≤ coord k p ∧ coord k p ≤ coord k c + m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases k <;> simp [coord] <;> omega

/-- 1. Nothing reaches the place L steps ahead before L ticks, along any axes. -/
theorem nothing_arrives_before_L_ticks (k : Fin 3) (c : V3) (q : Num4) (L : ℕ) (l : List (Fin 3))
    (h : l.length < L) : runTicks l (onlyAt c q) (stepsAhead k L c) = ⟨0, 0, 0, 0⟩ := by
  apply in_n_ticks_a_number_at_one_place_reaches_nothing_more_than_n_steps_away
  intro hb
  have := (inBox_coord k c _ _ hb).2
  rw [coord_stepsAhead] at this
  omega

/-- 1. The same behind. -/
theorem nothing_arrives_behind_before_L_ticks (k : Fin 3) (c : V3) (q : Num4) (L : ℕ) (l : List (Fin 3))
    (h : l.length < L) : runTicks l (onlyAt c q) (stepsBehind k L c) = ⟨0, 0, 0, 0⟩ := by
  apply in_n_ticks_a_number_at_one_place_reaches_nothing_more_than_n_steps_away
  intro hb
  have := (inBox_coord k c _ _ hb).1
  rw [coord_stepsBehind] at this
  omega

theorem runTicks_replicate_succ (k : Fin 3) (n : ℕ) (ψ : V3 → Num4) :
    runTicks (List.replicate (n + 1) k) ψ = tickField k (runTicks (List.replicate n k) ψ) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, runTicks, ih, List.replicate_succ, runTicks]

/-- 2. The front along an axis: after L ticks along k the place L steps ahead holds the relayed number's part
with the axis. -/
theorem the_front_along_an_axis_arrives_at_L_ticks (k : Fin 3) (c : V3) (q : Num4) (n : ℕ) :
    runTicks (List.replicate (n + 1) k) (onlyAt c q) (stepsAhead k (n + 1) c) = withPart (relay q) := by
  induction n with
  | zero =>
    rw [runTicks_replicate_succ]
    have h0 : runTicks (List.replicate 0 k) (onlyAt c q) (ahead k (stepsAhead k 1 c)) = ⟨0, 0, 0, 0⟩ :=
      nothing_arrives_before_L_ticks k c q 2 _ (by simp)
    simp only [tickField, stepsAhead, behind_ahead] at h0 ⊢
    rw [h0]
    simp [runTicks, onlyAt, withPart, relay]
  | succ n ih =>
    rw [runTicks_replicate_succ]
    have h0 : runTicks (List.replicate (n + 1) k) (onlyAt c q) (stepsAhead k (n + 3) c) = ⟨0, 0, 0, 0⟩ :=
      nothing_arrives_before_L_ticks k c q (n + 3) _ (by simp)
    have hb : behind k (stepsAhead k (n + 2) c) = stepsAhead k (n + 1) c := by
      rw [show stepsAhead k (n + 2) c = ahead k (stepsAhead k (n + 1) c) from rfl, behind_ahead]
    have ha : ahead k (stepsAhead k (n + 2) c) = stepsAhead k (n + 3) c := rfl
    simp only [tickField, hb, ha, ih, h0]
    simp [withPart, relay]

/-- 3. A part against the axis goes behind, turned a quarter turn a step. -/
theorem a_part_against_the_axis_turns_a_quarter_turn_a_step (k : Fin 3) (P : V3) (q : Num4) (n : ℕ) :
    runTicks (List.replicate (n + 1) k) (onlyAt P q) (stepsBehind k (n + 1) P) =
      ofAgainst (turnPair^[n] ((relay q).y, (relay q).z)) := by
  induction n with
  | zero =>
    rw [runTicks_replicate_succ]
    have h0 : runTicks (List.replicate 0 k) (onlyAt P q) (behind k (stepsBehind k 1 P)) = ⟨0, 0, 0, 0⟩ :=
      nothing_arrives_behind_before_L_ticks k P q 2 _ (by simp)
    simp only [tickField, stepsBehind, ahead_behind] at h0 ⊢
    rw [h0]
    simp [runTicks, onlyAt, ofAgainst, relay]
  | succ n ih =>
    rw [runTicks_replicate_succ]
    have h0 : runTicks (List.replicate (n + 1) k) (onlyAt P q) (stepsBehind k (n + 3) P) = ⟨0, 0, 0, 0⟩ :=
      nothing_arrives_behind_before_L_ticks k P q (n + 3) _ (by simp)
    have ha : ahead k (stepsBehind k (n + 2) P) = stepsBehind k (n + 1) P := by
      rw [show stepsBehind k (n + 2) P = behind k (stepsBehind k (n + 1) P) from rfl, ahead_behind]
    have hb : behind k (stepsBehind k (n + 2) P) = stepsBehind k (n + 3) P := rfl
    simp only [tickField, hb, ha, ih, h0]
    rw [Function.iterate_succ_apply']
    simp [ofAgainst, relay, turnPair]

/-- 4. Along an axis the first arrival is at tick L. -/
theorem the_front_arrives_no_sooner_and_no_later (k : Fin 3) (c : V3) (q : Num4) (n : ℕ) :
    (∀ l : List (Fin 3), l.length < n + 1 → runTicks l (onlyAt c q) (stepsAhead k (n + 1) c) = ⟨0, 0, 0, 0⟩) ∧
      runTicks (List.replicate (n + 1) k) (onlyAt c q) (stepsAhead k (n + 1) c) = withPart (relay q) :=
  ⟨fun l hl => nothing_arrives_before_L_ticks k c q (n + 1) l hl, the_front_along_an_axis_arrives_at_L_ticks k c q n⟩

/-- 5. L steps behind L steps ahead is the start. -/
theorem back_and_forth (k : Fin 3) (n : ℕ) (c : V3) : stepsBehind k n (stepsAhead k n c) = c := by
  have e1 : ∀ m x, stepsAhead k m x = (ahead k)^[m] x := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [stepsAhead, ih, Function.iterate_succ_apply']
  have e2 : ∀ m x, stepsBehind k m x = (behind k)^[m] x := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [stepsBehind, ih, Function.iterate_succ_apply']
  rw [e1, e2]
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (behind k), Function.iterate_succ_apply' (ahead k), behind_ahead, ih]

theorem relay_ofAgainst (u : ℤ × ℤ) : ((relay (ofAgainst u)).y, (relay (ofAgainst u)).z) = turnPair u := by
  simp [relay, ofAgainst, turnPair]

/-- 6. A round trip of L steps each way: the reply of the arriving pair, sent back from L steps ahead, reaches the
start L ticks later, none of it sooner, turned L quarter turns. -/
theorem a_round_trip_of_L_each_way_takes_2L_ticks_and_turns_the_pair_L_quarter_turns
    (k : Fin 3) (c : V3) (q : Num4) (n : ℕ) :
    let P := stepsAhead k (n + 1) c
    let a := ((runTicks (List.replicate (n + 1) k) (onlyAt c q) P).r,
      (runTicks (List.replicate (n + 1) k) (onlyAt c q) P).x)
    a = ((relay q).r, (relay q).x) ∧
      (∀ l : List (Fin 3), l.length < n + 1 → runTicks l (onlyAt P (ofAgainst a)) c = ⟨0, 0, 0, 0⟩) ∧
      runTicks (List.replicate (n + 1) k) (onlyAt P (ofAgainst a)) c = ofAgainst (turnPair^[n + 1] a) := by
  intro P a
  have hfront := the_front_along_an_axis_arrives_at_L_ticks k c q n
  have ha : a = ((relay q).r, (relay q).x) := by
    show ((runTicks (List.replicate (n + 1) k) (onlyAt c q) P).r,
      (runTicks (List.replicate (n + 1) k) (onlyAt c q) P).x) = _
    rw [show P = stepsAhead k (n + 1) c from rfl, hfront]; rfl
  have hc : stepsBehind k (n + 1) P = c := back_and_forth k (n + 1) c
  refine ⟨ha, fun l hl => ?_, ?_⟩
  · rw [← hc]; exact nothing_arrives_behind_before_L_ticks k P _ (n + 1) l hl
  · rw [← hc, a_part_against_the_axis_turns_a_quarter_turn_a_step, relay_ofAgainst,
      ← Function.iterate_succ_apply]

/-- 7. Four quarter turns are none. -/
theorem four_quarter_turns_are_none (u : ℤ × ℤ) : turnPair^[4] u = u := by
  obtain ⟨a, b⟩ := u
  simp [turnPair]

theorem turnPair_iterate_four_mul (j : ℕ) (u : ℤ × ℤ) : turnPair^[4 * j] u = u := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, four_quarter_turns_are_none, ih]

theorem turnPair_iterate_mod (m : ℕ) (u : ℤ × ℤ) : turnPair^[m] u = turnPair^[m % 4] u := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [Function.iterate_add_apply, turnPair_iterate_four_mul]

/-- 7. Where two pairs meet: four times the weight when the turns agree modulo four, nought two apart, twice one
apart. -/
theorem where_two_pairs_meet (m n : ℕ) (u : ℤ × ℤ) :
    meet (turnPair^[m] u) (turnPair^[n] u) =
      (if m % 4 = n % 4 then 4 else if (m + 2) % 4 = n % 4 then 0 else 2) * wt2 u := by
  rw [turnPair_iterate_mod m, turnPair_iterate_mod n]
  have hm : (m + 2) % 4 = (m % 4 + 2) % 4 := by omega
  rw [hm]
  have am : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have an : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = a at am ⊢
  generalize n % 4 = b at an ⊢
  obtain ⟨x, y⟩ := u
  interval_cases a <;> interval_cases b <;> simp [turnPair, meet, wt2] <;> ring

/-- 8. Two arms of L1 and L2 steps, along any two axes, return the arriving pair turned L1 and L2 quarter turns,
and where they meet the weight goes by the difference of the arms modulo four. -/
theorem two_arms_interfere (k1 k2 : Fin 3) (c : V3) (q : Num4) (n1 n2 : ℕ) :
    let a := ((relay q).r, (relay q).x)
    runTicks (List.replicate (n1 + 1) k1) (onlyAt (stepsAhead k1 (n1 + 1) c) (ofAgainst a)) c =
        ofAgainst (turnPair^[n1 + 1] a) ∧
      runTicks (List.replicate (n2 + 1) k2) (onlyAt (stepsAhead k2 (n2 + 1) c) (ofAgainst a)) c =
        ofAgainst (turnPair^[n2 + 1] a) ∧
      meet (turnPair^[n1 + 1] a) (turnPair^[n2 + 1] a) =
        (if (n1 + 1) % 4 = (n2 + 1) % 4 then 4 else if (n1 + 1 + 2) % 4 = (n2 + 1) % 4 then 0 else 2) * wt2 a := by
  intro a
  have r1 := (a_round_trip_of_L_each_way_takes_2L_ticks_and_turns_the_pair_L_quarter_turns k1 c q n1)
  have r2 := (a_round_trip_of_L_each_way_takes_2L_ticks_and_turns_the_pair_L_quarter_turns k2 c q n2)
  simp only at r1 r2
  rw [r1.1] at r1
  rw [r2.1] at r2
  exact ⟨r1.2.2, r2.2.2, where_two_pairs_meet _ _ a⟩

/-- 9. Arms that agree weigh twice what arms one step apart weigh. -/
theorem agreeing_arms_weigh_twice_arms_a_quarter_turn_apart (m : ℕ) (u : ℤ × ℤ) :
    meet (turnPair^[m] u) (turnPair^[m] u) = 2 * meet (turnPair^[m] u) (turnPair^[m + 1] u) := by
  rw [where_two_pairs_meet, where_two_pairs_meet]
  have h1 : ¬ m % 4 = (m + 1) % 4 := by omega
  have h2 : ¬ (m + 2) % 4 = (m + 1) % 4 := by omega
  simp [h1, h2]
  ring

end APFSib.LightClock
