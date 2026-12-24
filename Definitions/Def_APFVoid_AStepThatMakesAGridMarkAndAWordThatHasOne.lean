/-
name: APFVoid_AStepThatMakesAGridMarkAndAWordThatHasOne
title: A step that makes a grid mark and a word that has one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: make, writes, seed, start. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfOneForwardVisitMadeUpWithVacantOnesThatOfSeveralAndAReturnFromTheOneToTheOther
import Theorems.Thm_APFVoid_A_history_with_the_three_reversal_noughts_can_be_brought_back_to_one_visit_made_up_with_vacant_ones_by_a_word_that_keeps_no_new_record_exactly_when_the_fourth_holds

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField onlyAt behind ahead)

open APFPaper6.MarkWorld (relay)

open APFPaper6.TwoWays (Joint2 cmul)

open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.CornerScalar (state joint field num)

open APFOne.LoadedInlet (fly)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice gain advance impulse exchange)

open Seeker.Dispatch (keys Room)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)

open Seeker.Return (satisfies)

open Seeker.Order102 (previous102)

open Seeker.Price086 (bill86)

open Seeker.Reuse116

noncomputable section

namespace Astra.Erase047

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

open Astra.ReferenceReach096

open Astra.LapTests096 (coordinates)

open Astra.EmissionMultiplicity (kept W source)

open Astra.TwoRouteCounts096 (room)

open Astra.JointReading096 (finalRoom)

open Astra.Lone096 (Tap Tape cell done)

open Astra.Divide047 (point)

def make {g j : Ctx} : Fr g j → Prop
  | .grid _ (.mk _ _ _ _) | .grid _ (.mkPair _ _ _) => True
  | _ => False

def writes {g j : Ctx} : Word Fr g j → Prop
  | .nil _ => False
  | .cons f w => make f ∨ writes w

def seed (j : Joint2) := onlyAtJ site site (gainPair false j)

def start := joint Seeker.Derivation.zeroGain TwoWays.singlet

end Astra.Erase047
