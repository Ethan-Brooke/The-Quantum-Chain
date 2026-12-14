/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_ThePlanarCoreForLinkGeometryAndReceiverExecution
title: Planar core in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, PlanarCore142.lean and its original source and build records.
statement: Defines planar core data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_pickup_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_receiver_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.PlanarTrial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

abbrev Flux := ℤ → ℤ → ZMod 4

def pick : Fr gTwo gTwo := .grid _ (.mk _ true pickup false)

def catchKey := TiedGrid.wayRec true (context 5).1 detector true

def pickKey := TiedGrid.wayRec true gTwo.1 pickup false

def pickAddr : Rec gTwo := Sum.inl pickKey

def catchAddr : Rec gTwo := Sum.inl catchKey

def catchFr : Fr (context 5) (context 5) := .grid _ (.mk _ true detector true)

def reread : Fr (context 5) (context 5) := .grid _ (.rd _ true detector true)

def fromPickup : Word Fr gTwo (context 5) := (Word.single pick).append (flight 5)

def firstFlight : Word Fr gTwo gTwo := flight 6

def throughPickup : Word Fr gTwo (context 5) := firstFlight.append fromPickup

def close : Word Fr (context 5) gTwo :=
  .cons catchFr (.cons reread (.single (tick 5)))

def scan : Word Fr gTwo gTwo := throughPickup.append close

def full (k : Fin 2) : Word Fr gTwo gTwo := (Knock132.wholeWord k).append scan

def inlet (x : StQ gTwo) : StQ gTwo := reached 6 x

def mid (x : StQ gTwo) := reached 5 (actQO pick (inlet x))

def finish (x : StQ (context 5)) : StQ gTwo := actQO (tick 5) (actQO catchFr x)

def terminal (x : StQ gTwo) : StQ gTwo := finish (mid x)

noncomputable def paid := insert catchAddr (insert pickAddr keys)

end Seeker.PlanarTrial142
