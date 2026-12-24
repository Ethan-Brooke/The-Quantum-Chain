/-
name: APFVoid_WhenAWordPutInCanBeRunOnTwoComparisonsAndWhenNothingAfterTellsIt
title: When a word put in can be run on two comparisons and when nothing after tells it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: admits, dead. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HowAWordThatWritesNothingMovesTheField
import Definitions.Def_APFVoid_AComparisonWithAWordPutInBeforeItsLastVisits
import Theorems.Thm_APFVoid_A_word_on_096_that_writes_nothing_on_the_grid_moves_the_field_by_a_motion_that_goes_with_every_lap_of_the_reference_and_of_the_signal_whatever_the_word_does
import Theorems.Thm_APFVoid_A_word_put_into_a_comparison_on_096_before_its_last_visits_is_charged_the_three_paid_keys_and_its_own_and_what_remains_runs_on_from_the_live_cut_as_before

set_option autoImplicit false

noncomputable section

namespace Astra.Exclude051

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

open Insert051 (insert price exit)

open Live051 (mid)

open Tail051 (move)

def admits (w : W) (p q : Tape) := ∃ z, Executes step (Insert051.insert w p q) source z

def dead (w : W) := ∀ p r : Tape, ∀ C,
    point C ((play p).append w)=point C ((play r).append w)

end Astra.Exclude051
