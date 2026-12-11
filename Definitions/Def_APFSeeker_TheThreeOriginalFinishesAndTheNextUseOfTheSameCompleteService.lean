/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheThreeOriginalFinishesAndTheNextUseOfTheSameCompleteService
title: Three histories from the same cut and reuse of the original word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: The next use is the unchanged service after a specified number of original flights. The three alternatives start with the identical original service and the same outward instrumentation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheRepeatedPairOfMarkReadAndHomeWriteOnTheOriginalGrid
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.Offer115
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (laps101)

namespace Seeker.Reuse116

/-- Alternative complete histories after exactly the same instrumented outward cut. -/
inductive Route where
  | recover
  | keep
  | onward
  deriving DecidableEq

def depth (b : Bool) (r : Route) : ℕ :=
  previous102 b + match r with
    | .recover => 0
    | .keep => 1
    | .onward => 2

def prefixWord (b : Bool) : Route → LocalWord
  | .recover => history b b (!b)
  | .keep => sameWord.val.2.append ((outward b).append (pKeepTwo site).val.2)
  | .onward => continueFlight b

def finish (b : Bool) (r : Route) (y : Room) : Room :=
  match r with
  | .recover => returned b y
  | .keep => ServingMotion.finish (first b y)
  | .onward => mark true (advance (first b y))

/-- k additional unmarked flights followed by the exact original serving word. -/
def reuse (k : ℕ) : LocalWord := (laps101 k).append sameWord.val.2
def complete (b : Bool) (r : Route) (k : ℕ) : LocalWord :=
  (prefixWord b r).append (reuse k)

/-- All future admissions from the original launch with this entire prefix already counted. -/
def remaining (C : NNReal) (x : Room) (w : LocalWord) : WordFrom Fr gTwo → Prop :=
  fun u => InClass C gTwo x ⟨u.1,w.append u.2⟩

end Seeker.Reuse116
