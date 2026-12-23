/-
name: APFVoid_TheComparerOnABlankLaneTheMatchedRereadAndTheWholeKeptSet
title: The comparer on a blank lane, the matched reread, and the whole kept set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. front, row, supply, attached, held: the lanes, the inlet and the register on a blank book.
 2. readAfter, full: the reread after the service, and the kept addresses.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheComparerJoinedToTheInletsOwnLaneBookAndCarriedBesideTheService
import Theorems.Thm_APFVoid_the_record_of_opposition_made_before_the_writer_is_still_read_after_the_keeper_at_five_or_six_addresses

set_option autoImplicit false

namespace Astra.TwoPortMarks093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord)

open OccupiedFlight (charge charge_append)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish)

open KeptSign093 (settingWord controlRoom)

open PortComparer093 (port arm back acquire split forkIn forkOut)

open RegisteredPorts093 (index mode restored restoredEq carry carrying)

open InletControl093 (command setting)

open InletRelay093 (goalField)

open InletRecords093 (input deliver sample after tag oldKey LedgerKey)

/-- Lane one goes through its normal crossing with an initially blank book.
    The other occupied lane optionally keeps its original inlet witness. -/
def front (keep : Bool) (i : Fin 4) : Word MarkWorld.Fr 0 1 :=
  if keep && i==2 then sample i else .single (.cross 0)

def row (keep : Bool) (F : TwoWaysGrid.JField) (i : Fin 4) : MarkWorld.St :=
  if keep && i==2 then after F i else MarkWorld.act (.cross 0) (input F i)

def supply (keep : Bool) (x : Room) := deliver (command x) x (row keep x.1.2)

def attached (keep : Bool) (x : Room) : MarkWorld.St :=
  ((row keep x.1.2 1).1,(PortComparer093.feed (supply keep x).1.2).2)

def held (b : Bool) (a : MarkWorld.St) := MarkWorld.act (.mk 0 b) (split a)

/-- A matched reread executes and leaves both the signal room and meter unchanged. -/
def readAfter (r : Room) (a : MarkWorld.St) (b : Bool) : Prop :=
  Executes MarkWorld.step (PortComparer093.read b) (r,a).2 (r,a).2

noncomputable def full (w : Word Fr gTwo gTwo) (keep s : Bool) (u : Word MarkWorld.Fr 0 0) : Finset LedgerKey :=
  (charge (w.append sameWord.val.2)).map oldKey ∪
    (Finset.univ.biUnion fun i => (MarkWorld.resource 0 ⟨1,front keep i⟩).map (tag i)) ∪
    (MarkWorld.resource 1 ⟨0,acquire s⟩).map (tag 1) ∪ (MarkWorld.resource 0 ⟨0,u⟩).map (tag 1)

end Astra.TwoPortMarks093
