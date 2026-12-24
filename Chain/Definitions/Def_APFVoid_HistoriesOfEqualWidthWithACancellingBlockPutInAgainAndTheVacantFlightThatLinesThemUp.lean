/-
name: APFVoid_HistoriesOfEqualWidthWithACancellingBlockPutInAgainAndTheVacantFlightThatLinesThemUp
title: Histories of equal width with a cancelling block put in again, and the vacant flight that lines them up
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Index, base, inputs, gap, waitFor, target, result. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AHistoryWithABlockPutInAgainAndATagFromOutsideThatPicksTheWord
import Theorems.Thm_APFVoid_If_one_block_of_visits_put_in_again_any_number_of_times_is_to_change_no_answer_a_controller_has_at_most_as_many_full_answers_as_it_has_tags_given_to_it_from_outside

set_option autoImplicit false

noncomputable section

namespace Astra.Price052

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

open Watch052 (Cut accepted every recover)

open Memory052 (pad)

open Flight047 (flight)

open SameStop096 (Ends)

open Later048 (later time)

abbrev Index (N : ℕ) := Fin (N+1)

variable {N : ℕ} {M : Type} [Fintype M] {x : Tape → W}

def base (i : Index N) := Balance046.form N i.val

def inputs (s : Tape) (i j : Index N) := pad s (base i) j.val

def gap (s : Tape) (j : Index N) := s.length * (N-j.val)

def waitFor (s : Tape) (j : Index N) := flight (4*gap s j) (4*gap s j)

def target (s : Tape) (i j : Index N) := later (gap s j) (inputs s i j)

def result (s : Tape) (i j : Index N) := (done (inputs s i j)).append (waitFor s j)

end Astra.Price052
