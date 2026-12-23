/-
name: APFVoid_TheComparerJoinedToTheInletsOwnLaneBookAndCarriedBesideTheService
title: The comparer joined to the inlet's own lane book and carried beside the service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. index, early, lanes, signed, restored, connected: the trial's setting, lanes and rooms.
 2. carrying, earlyKeys, hist, offer: running beside the service, and the kept addresses.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes
import Theorems.Thm_APFVoid_two_native_crossings_and_a_bank_of_two_guarded_makes_record_whether_the_two_ports_agree_and_give_the_ports_back

set_option autoImplicit false

namespace Astra.RegisteredPorts093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord)

open OccupiedFlight (charge charge_append)

open PortFlight093 (seed writerAt)

open PortDelivery093 (start finish)

open KeptSign093 (settingWord controlRoom)

open InletControl093 (command setting)

open InletRelay093 (goalField)

open PortComparer093 (arm port feed forkOut forkIn back acquire mark read)

open InletRecords093 (input sample after deliver tag oldKey LedgerKey)

def index (s : Bool) : Fin 4 := if s then 0 else 2

/-- With the thin inlet, the second populated lane crosses without an early make. -/
def early (both : Bool) (i : Fin 4) : Word MarkWorld.Fr 0 1 :=
  if !both && i==2 then .single (.cross 0) else sample i

def lanes (both : Bool) (F : TwoWaysGrid.JField) (i : Fin 4) : MarkWorld.St :=
  if !both && i==2 then MarkWorld.act (.cross 0) (input F i) else after F i

def signed (both : Bool) (x : Room) := deliver (command x) x (lanes both x.1.2)

def restored (x : Room) : Room := ((x.1.1,back x.1.2),x.2)

/-- The analyser reuses the lane book produced on this very inlet history. -/
def connected (both : Bool) (x : Room) : MarkWorld.St :=
  ((lanes both x.1.2 1).1,(feed (signed both x).1.2).2)

/-- Original writer and keeper on the signal room; the meter book stays physically separate. -/
def carrying (g h : Ctx) (f : Fr g h) (x : St g × MarkWorld.St) (y : St h × MarkWorld.St) : Prop :=
  step g h f x.1 y.1 ∧ y.2=x.2

noncomputable def earlyKeys (both : Bool) : Finset LedgerKey :=
  Finset.univ.biUnion fun i => (MarkWorld.resource 0 ⟨1,early both i⟩).map (tag i)

noncomputable def hist (w : Seeker.Trial150.LocalWord) (both s : Bool) : Finset LedgerKey :=
  (charge (w.append sameWord.val.2)).map oldKey ∪ earlyKeys both ∪
    (MarkWorld.resource 1 ⟨0,acquire s⟩).map (tag 1)

noncomputable def offer (w : Seeker.Trial150.LocalWord) (both s : Bool) : Finset LedgerKey :=
  hist w both s ∪ (MarkWorld.resource 0 ⟨0,read false⟩).map (tag 1)

end Astra.RegisteredPorts093
