/-
name: APFVoid_AnAnswerThatGoesByThePaidContinuationsAlone
title: An answer that goes by the paid continuations alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: reads. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenAWordPutInCanBeRunOnTwoComparisonsAndWhenNothingAfterTellsIt
import Theorems.Thm_APFVoid_A_word_on_the_three_paid_keys_put_into_two_comparisons_that_end_at_the_same_reach_either_is_told_by_nothing_after_or_leaves_the_two_alike_to_every_paid_continuation

set_option autoImplicit false

noncomputable section

namespace Astra.Swap051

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

open Exclude051 (admits dead)

open Tail051 (move)

variable {Y : Type*}

/-- The answer may use the complete paid profile at any budget. -/
def reads (A : W → Y) := ∀ x y, (∀ C, point C x=point C y) → A x=A y

end Astra.Swap051
