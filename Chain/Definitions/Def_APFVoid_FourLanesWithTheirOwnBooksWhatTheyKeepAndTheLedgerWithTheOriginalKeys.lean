/-
name: APFVoid_FourLanesWithTheirOwnBooksWhatTheyKeepAndTheLedgerWithTheOriginalKeys
title: Four lanes with their own books, what they keep, and the ledger with the original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. component, input, contact, monitored, sample, after: a joint's entry, a lane, and what is run on it.
 2. joined, deliver: the lanes put together. rowKeys, LedgerKey, tag, oldKey, meters, ledger: the kept addresses.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_original_writer_and_keeper_run_on_both_signs_and_the_bill_is_five_just_when_the_inlet_adds_two_keys
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between

set_option autoImplicit false

namespace Astra.InletRecords093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortSettings093

open Astra.InletRelay093 (Setting amplitude route)

open Astra.InletControl093 (stage panel setting command)

/-- Slot order is upper/upper, upper/lower, lower/upper, lower/lower of the joint.
    Each physical register has its own mark-world book. -/
def component (j : TwoWays.Joint2) (i : Fin 4) : ℤ × ℤ :=
  match i with
  | 0 => (j.1.r,j.1.x)
  | 1 => (j.1.y,j.1.z)
  | 2 => (j.2.r,j.2.x)
  | 3 => (j.2.y,j.2.z)

def input (F : JField) (i : Fin 4) : MarkWorld.St :=
  let l := component (F site (port93 false)) i
  let r := component (F site (port93 true)) i
  (fun _ => false,⟨l.1,l.2,r.1,r.2⟩)

def contact : MarkWorld.Rc := (0,true)

def monitored (i : Fin 4) : Bool := i==1 || i==2

def sample (i : Fin 4) : Word MarkWorld.Fr 0 1 :=
  if monitored i then
    .cons (.mk 0 true) (.cons (.rd 0 true) (.single (.cross 0)))
  else .single (.cross 0)

def after (F : JField) (i : Fin 4) : MarkWorld.St :=
  (fun k => monitored i && decide (k=contact), MarkWorld.relay (input F i).2)

/-- Reassemble the four native outputs rather than inserting a prescribed packet. -/
def joined (v : Fin 4 → MarkWorld.St) (left : Bool) : TwoWays.Joint2 :=
  let row := fun (a b : Fin 4) => if left then
    (⟨(v a).2.r,(v a).2.x,(v b).2.r,(v b).2.x⟩ : Num4) else
    ⟨(v a).2.y,(v a).2.z,(v b).2.y,(v b).2.z⟩
  (row 0 1,row 2 3)

def deliver (s : Setting) (x : Room) (v : Fin 4 → MarkWorld.St) : Room :=
  let F : JField := fun p q =>
    if s = .bypass then x.1.2 p q else
    if p=site ∧ q=port93 false then joined v true else
    if p=site ∧ q=port93 true then
      if s = .opposed then turnJ (turnJ (joined v false)) else joined v false
    else x.1.2 p q
  ((x.1.1,F),x.2)

def rowKeys (i : Fin 4) := MarkWorld.resource 0 ⟨1,sample i⟩

abbrev LedgerKey := Sum (Rec gTwo) (Fin 4 × MarkWorld.Rc)

def tag (i : Fin 4) : MarkWorld.Rc ↪ LedgerKey := ⟨fun a => .inr (i,a),by simp [Function.Injective]⟩

def oldKey : Rec gTwo ↪ LedgerKey := ⟨Sum.inl,Sum.inl_injective⟩

def meters : Finset LedgerKey := Finset.univ.biUnion fun i => (rowKeys i).map (tag i)

noncomputable def ledger (w : Seeker.Trial150.LocalWord) : Finset LedgerKey :=
  (charge (w.append sameWord.val.2)).map oldKey ∪ meters

end Astra.InletRecords093
