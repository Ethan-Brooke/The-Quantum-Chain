/-
name: APFVoid_SeekersTwoPreparationsReplayedFromTheStartOfWriter093
title: Seeker's two preparations replayed from the start of writer 093
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. prepWord, cut, serviceWord: the preparation, its room, and the word with the service.
 2. returned: what the writer keeps. plusMask, nextMask, lastFive, readings: the fields on the way, for the computation.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_prewrite_flight_and_original_service_execute_with_their_full_address_union
import Definitions.Def_APFSeeker_TheOriginalPrewriteWordAtThePositiveFirstWaySite
import Definitions.Def_APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl
import Theorems.Thm_APFVoid_with_the_second_packet_left_out_the_writers_guard_fails_and_with_the_reference_changed_both_signs_are_written_at_three_epsilon

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.FourReplay093

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open TwoWaysGrid (zeroJ)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker

open Astra.PortFlight093 Astra.PortDelivery093

noncomputable def prepWord (first : Bool) := if first then Pre128.preword else Match128.preword

noncomputable def cut (first : Bool) (m : Memory) := FieldContinuation.terminal (prepWord first) (start m)

noncomputable def serviceWord (first : Bool) := (prepWord first).append sameWord.val.2

def returned (first : Bool) : TwoWays.Joint2 :=
  if first then (⟨0,0,-8,8⟩,⟨8,8,0,0⟩) else (⟨0,0,8,-8⟩,⟨8,8,0,0⟩)

def plusMask (p q : V3) : TwoWays.Joint2 :=
  if p = Pre128.site1 then
    if q = site then (⟨1,-1,1,-1⟩,⟨0,0,0,0⟩)
    else if q = port93 false then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else zeroJ
  else zeroJ

def nextMask := TwoWaysGrid.onlyAtJ site Match128.source (⟨-2,2,0,0⟩,⟨2,-2,0,0⟩)

def lastFive (tick : Fin 3 → TwoWaysGrid.JField → TwoWaysGrid.JField) (F : TwoWaysGrid.JField) :=
  tick 0 (tick 2 (tick 1 (tick 0 (tick 2 F))))

def readings (first : Bool) (F : TwoWaysGrid.JField) : Prop :=
  F site (port93 true) = zeroJ ∧ F site site ≠ FirstPairRecord.rawJoint false ∧ writerAt 2 F = returned first

end Astra.FourReplay093
