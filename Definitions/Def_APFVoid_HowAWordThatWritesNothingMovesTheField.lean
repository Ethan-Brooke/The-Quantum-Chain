/-
name: APFVoid_HowAWordThatWritesNothingMovesTheField
title: How a word that writes nothing moves the field
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: unit, motion, cycle, shift. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys
import Definitions.Def_APFVoid_TheRoomOfAComparisonWhileItIsLive
import Theorems.Thm_APFVoid_While_a_comparison_on_096_is_live_its_room_is_told_by_how_far_its_reference_and_its_signal_reach_and_it_follows_at_a_budget_of_three_just_what_any_other_live_one_does

set_option autoImplicit false

noncomputable section

namespace Astra.Flow051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

/-- Field action where the word does not make a grid record. -/
def unit {g j : Ctx} (f : Fr g j) : JField → JField := by
  cases f with
  | marks => exact id
  | knockBoth => exact turnField
  | @grid c c' m f =>
    cases f with
    | tick1 => exact tickFirst (c.1+1)
    | tick2 => exact tickSecond (c.2+1)
    | rd | rdPair | mk | mkPair => exact id

def motion {g j : Ctx} : Word Fr g j → JField → JField
  | .nil _ => id
  | .cons f w => motion w ∘ unit f

def cycle (f : Fin 3 → JField → JField) (i : Fin 3) := f i ∘ f (i+2) ∘ f (i+1)

def shift (n : ℕ) (v : JField) := firstLap^[4] (secondLap^[n] v)

end Astra.Flow051
