/-
name: APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl
title: The kept joint of writer 093, and the early home write as a control
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. kept: the archived kept joint for a signed value. early, earlyField: an early write at home.
 2. turnsFor, control, cut, signed: the control's word, its room, and its value.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon

set_option autoImplicit false

namespace Astra.FixedControls093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writer writeServe)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortGate093

/-- The real-input restriction of the archived 093 kept joint, in its original orientation. -/
def kept (a : ℤ) : TwoWays.Joint2 := (⟨0,0,0,a⟩,⟨0,-a,0,0⟩)

/-- An early home write removes the packet at port one. It is a control for
    reading the two correct signed numbers after physically changing the reference. -/
def early (s : Room) := act (writer site) s

def earlyField := onlyAtJ site site (gainPair false (FirstPairRecord.rawJoint false))

def turnsFor (positive : Bool) : ℕ := if positive then 2 else 0

def control (positive : Bool) : LocalWord := (Word.single (writer site)).append (turns (turnsFor positive))

def cut (positive : Bool) (m : Memory) := spun (turnsFor positive) (early (start m))

def signed (positive : Bool) : ℤ := if positive then 4 else -4

end Astra.FixedControls093
