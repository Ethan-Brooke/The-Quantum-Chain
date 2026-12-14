/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_TheCurrentForCentreChargeAndFieldReadings
title: Current in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Current155.lean and its original source and build records.
statement: Contributions carried in the positive and negative directions, evaluated on the native two columns (rows when the first coordinate moves).
-/
import Theorems.Thm_APFSeeker_the_route_statements_for_matched_flights_and_remote_reception
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_every_turn_keeps_the_weight_each_tick_doubles_it_and_each_test_shares_it_out_so_the_forced_score_does_the_same

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2 jweight)

open APFPaper6.TwoWaysGrid (JField swapJ tickFirst tickSecond)

open APFPaper6.MarkGrid (ahead behind)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (afterLap)

open Seeker.Route153 (arrival)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Current155

abbrev Tick := Bool × Fin 3

def applyTick (t : Tick) (F : JField) : JField :=
  if t.1 then tickFirst t.2 F else tickSecond t.2 F

/-- Contributions carried in the positive and negative directions, evaluated
on the native two columns (rows when the first coordinate moves). -/
def forward (v : Num4) : ℤ := (MarkWorld.relay v).r ^ 2 + (MarkWorld.relay v).x ^ 2

def backward (v : Num4) : ℤ := (MarkWorld.relay v).y ^ 2 + (MarkWorld.relay v).z ^ 2

def outPlus (J : Joint2) : ℤ := forward J.1 + forward J.2

def outMinus (J : Joint2) : ℤ := backward J.1 + backward J.2

def slice (t : Tick) (F : JField) (p q : V3) : V3 → Joint2 :=
  if t.1 then fun a => swapJ (F a q) else fun a => F p a

def place (t : Tick) (p q : V3) : V3 := if t.1 then p else q

def incoming (t : Tick) (F : JField) (p q : V3) : ℤ × ℤ :=
  let atPlace := slice t F p q
  let a := place t p q
  (outPlus (atPlace (behind t.2 a)), outMinus (atPlace (ahead t.2 a)))

def netIn (t : Tick) (F : JField) (p q : V3) : ℤ :=
  let here := slice t F p q (place t p q)
  (incoming t F p q).1 + (incoming t F p q).2 - (outPlus here + outMinus here)

def evolve : List Tick → JField → JField
  | [], F => F
  | t :: rest, F => evolve rest (applyTick t F)

def integrated : List Tick → JField → V3 → V3 → ℤ
  | [], _, _, _ => 0
  | t :: rest, F, p, q => 2 ^ rest.length * netIn t F p q + integrated rest (applyTick t F) p q

def ticks (w : Bool) : List Tick := [(w,1),(w,2),(w,0)]

def wordTicks (k : Bool) : List Tick := ticks (!k) ++ ticks (!k) ++ ticks false ++ ticks false

end Seeker.Current155
