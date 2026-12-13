/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_two_ways_carry_each_native_impulse_to_its_own_four_lap_field
title: The native field rule carries each term through its two original coordinate laps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 6 original joint rule, pair transport theorem, and the zero-charge B06 flat laps of Seeker 130.
statement: Proves native additivity, transport of each product component and scalar covariance for the full fields.
-/
import Definitions.Def_APFSeeker_TheFlatFieldFlightOfFourLapsOnEachWay
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site)
namespace Seeker.Field134



private theorem firstAdd (i : Fin 3) (F G : JField) :
    tickFirst i (plus F G) = plus (tickFirst i F) (tickFirst i G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [plus,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,TwoWays.jadd,nadd] <;> ring

private theorem secondAdd (i : Fin 3) (F G : JField) :
    tickSecond i (plus F G) = plus (tickSecond i F) (tickSecond i G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [plus,tickSecond,MarkGrid.tickField,MarkWorld.relay,TwoWays.jadd,nadd] <;> ring

theorem lapsAdd (side : Bool) (n : ℕ) (F G : JField) :
    laps side n (plus F G) = plus (laps side n F) (laps side n G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases side <;> simp only [laps,ih,oneLap,if_false,if_true,Bool.false_eq_true,
      firstAdd,secondAdd]


theorem four (u : V3 → Num4) : many 4 u = flight 12 u := rfl

theorem firstProduct (n : ℕ) (u v : V3 → Num4) :
    laps true n (pairF u v) = pairF (many n u) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [laps,ih,oneLap,if_true,many,FieldLap130.singleLap,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair]

theorem secondProduct (n : ℕ) (u v : V3 → Num4) :
    laps false n (pairF u v) = pairF u (many n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [laps,ih,oneLap,Bool.false_eq_true,if_false,many,FieldLap130.singleLap,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair]

private theorem tickScale (k : Fin 3) (a b : ℤ) (u : V3 → Num4) :
    MarkGrid.tickField k (scale a b u) = scale a b (MarkGrid.tickField k u) := by
  funext p
  apply Num4.ext <;> simp only [scale,MarkGrid.tickField,MarkWorld.relay,TwoWays.cmul] <;> ring

theorem flightScale (n : ℕ) (a b : ℤ) (u : V3 → Num4) :
    flight n (scale a b u) = scale a b (flight n u) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [flight,ih,tickScale]
end Seeker.Field134
