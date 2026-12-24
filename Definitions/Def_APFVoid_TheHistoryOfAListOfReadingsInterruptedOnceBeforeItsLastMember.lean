/-
name: APFVoid_TheHistoryOfAListOfReadingsInterruptedOnceBeforeItsLastMember
title: The history of a list of readings interrupted once before its last member
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: experiment, blind, made. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AnAnswerThatGoesByThePaidContinuationsAlone
import Theorems.Thm_APFVoid_An_answer_read_off_the_paid_continuations_that_does_not_change_when_the_last_two_members_change_places_cannot_tell_more_than_the_reach_at_which_the_comparison_ends

set_option autoImplicit false

noncomputable section

namespace Astra.Family051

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

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFBuilder.Derived662 APFBuilder.Derived661 APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open Pair050 (line row)

open Swap051 (reads)

open Exclude051 (admits)

variable {n : ℕ} {Y : Type*}

/-- The original run, interrupted once just before the final member. -/
def experiment (w : W) : List (Outs n) → W
  | [] => done []
  | o::P => Insert051.insert w (line P) (row o)

def blind (w : W) (A : W → Y) (n : ℕ) :=
  ∀ (a b : Outs n) (P : List (Outs n)),
    A (experiment w (a::b::P))=A (experiment w (b::a::P))

def made (w : W) (P : List (Outs n)) := ∃ y, Executes APFOne.step (experiment w P) source y

variable (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : reads A) (h : blind w A n)

variable (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

end Astra.Family051
