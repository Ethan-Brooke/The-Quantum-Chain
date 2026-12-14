/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheUniformForFieldReadingsOnTheTwoLinkSources
title: Uniform in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Uniform144.lean and its original source and build records.
statement: Two final first-way ticks realign the clock after the recorded test.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Uniform144

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.TrialField140 (liftRoom)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

open Seeker.Trial142 (context tick flight reached served carried flightCharge flightRun physicalField uniqueEnd suffix)

def probe : V3 := ⟨0,3,0⟩

def entry := TiedGrid.wayRec true (context 13).1 probe false

def address : Rec gTwo := Sum.inl entry

def make : Fr (context 13) (context 13) := .grid _ (.mk _ true probe false)

def read : Fr (context 13) (context 13) := .grid _ (.rd _ true probe false)

/-- Two final first-way ticks realign the clock after the recorded test. -/
def acquire : Word Fr (context 13) gTwo :=
  .cons make (.cons read (.cons (tick 13) (.single (tick 14))))

def experiment : Word Fr gTwo gTwo := (flight 13).append acquire

def full (k : Fin 2) : Word Fr gTwo gTwo := (Knock132.wholeWord k).append experiment

def terminal (x : StQ (context 13)) : StQ gTwo := actQO (tick 14) (actQO (tick 13) (actQO make x))

noncomputable def output (L : LinksQ) (k : Fin 2) := terminal (reached 13 (liftRoom L (served k)))

end Seeker.Uniform144
