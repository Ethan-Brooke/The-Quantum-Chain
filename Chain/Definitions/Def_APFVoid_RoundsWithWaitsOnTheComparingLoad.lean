/-
name: APFVoid_RoundsWithWaitsOnTheComparingLoad
title: Rounds with waits on the comparing load
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: portsOf, play, load, padded, cells. And the line of places they fill.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun
import Theorems.Thm_APFVoid_Which_later_runs_of_meetings_bring_the_sign_to_nought_gives_how_often_each_of_the_four_pairs_was_met_and_two_histories_agree_on_it_just_when_one_reorders_the_other

set_option autoImplicit false

noncomputable section

namespace Astra.LevelTrial096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

open JointFlight096 (Slot code)

open RailReference096 (reference signal)

open SameStop096 (Ends coast)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

def portsOf (w : W) : RailReading096.Profile := fun way =>
  {n | ∃ q, InClass 2 gTwo source ⟨gTwo,w.append
    (.single (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) q))⟩}

def play (n : ℕ) := [a,a] ++ visits n

def load : Family := [0,1]

def padded (n k : ℕ) := coast (finished (play n) load load) k

def cells (n k : ℕ) := List.replicate k (none : Slot) ++ slots (play n) load load

end Astra.LevelTrial096
