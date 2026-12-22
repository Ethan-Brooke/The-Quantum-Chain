/-
name: APFVoid_TheTwoMakingsAfterTheWaitAndThePartsOfTheFieldThatCancelAtHome
title: The two makings after the wait, and the parts of the field that cancel at home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 The imports are replaced as the Seeker directs (354). Definitions are placed apart from theorems, and raised compute limits are
 dropped where they are not needed. No statement is changed.
status: definitions only.
statement: in words.
 1. chosen, column, row, pickup, picked, drift: the word and the state after each making. 2. beforeWrite, lateOffer, offer: the
    approach, and the whole offers. 3. incoming, component, light, focus, spread, piece, rest: the field and its two parts.
 4. extras: the two added addresses. darkReturn, experiment: the decision tree.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree
import Definitions.Def_APFVoid_TheTwoSettingsAfterTheEmissionOf096AndTheirWholeHistories
import Theorems.Thm_APFVoid_from_the_field_096_leaves_the_knocked_setting_fires_the_original_writer_with_the_full_task_and_the_unknocked_one_leaves_home_dark_each_at_three_epsilon

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.EmissionCancel096
noncomputable section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open APFOne.Seeker.TicksBeforePair (low)

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF madeFirstF gainPair)

open TwoWays (Joint2)

open LoadedInlet (fly)

open OccupiedFlight (charge charge_append)

open TurnWriter (writer writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (reached83 named83)

open Seeker.Lineage091 (nextSix91 atSix91 sixRuns91 nineWord91 nineState91 nineRuns91)

open Seeker.Held094 (tap94 reset94)

open Seeker.Handoff094 (before94)

open EmissionChoice096 (W launch settingPath handoff arm shown reset select timing prepare)

def chosen : W := (settingPath true).append (tap94.append (reset94.append (before94 true)))

def column : Fr gTwo gTwo := .grid _ (.mk (0,0) false low false)

def row : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)

def pickup : W := .cons column (.single row)

def picked := act row (act column (handoff true))

def drift := nineState91 picked

def beforeWrite : W := ((chosen.append pickup).append nineWord91).append nextSix91

def lateOffer : W := ((chosen.append pickup).append nineWord91).append Seeker.Coupling.trial

def offer (late : Bool) := if late then lateOffer else EmissionChoice096.whole false

def incoming : Joint2 := (⟨-4,0,0,-24⟩,⟨0,12,-8,0⟩)

def component : Joint2 := (⟨0,0,0,-24⟩,⟨0,0,0,0⟩)

def light : Joint2 := (⟨192,0,0,0⟩,⟨0,0,0,0⟩)

def focus := onlyAtJ site low component

def spread := fly (fly (fly focus))

def corner : V3 := ⟨2,2,2⟩

def piece := onlyAtJ site corner (spread site corner)

def rest : JField := fun p q => if p=site ∧ q=corner then zeroJ else spread p q

def extras : Finset (Rec gTwo) :=
  {inlE gTwo (TiedGrid.wayRec false (0,0) low false),inlE gTwo (TiedGrid.wayRec true (0,0) site true)}

def darkReturn : W := reset94.append ((before94 true).append
  (pickup.append (nineWord91.append Seeker.Coupling.trial)))

open FieldContinuation (answer Tree terminal)

open Seeker.Choice094 (policy94 branch94)

/-- The tapped mark selects the return in the same D522 experiment on either input.
    Only the waiting branch's return word is extended. -/
def experiment : Tree (Option Bool) gTwo :=
  .attempt 3 tap94 (.look (fun listed => listed Seeker.Held094.d94)
    (.attempt 3 darkReturn (.leaf (some true)) (.leaf none)) (branch94 3 false)) (.leaf none)

end

end Astra.EmissionCancel096
