/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_prewrite_flight_and_original_service_execute_with_their_full_address_union
title: The separated second-way preparation and the unchanged serving word execute on one trial and share a four-address bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, the original two-way making, the actual six ticks, the existing full service theorem and the three named service keys.
status: Original supplied world, under the two evaluated native guards.
statement: The positive making is the sole new key. The writer and keeper finish the full carried family. The service itself keeps its original price and future words count the complete spent union.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Match128
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)

namespace Seeker.Run128

theorem sixRun (s : Dispatch.Room) : Executes step Coupling.motion s (six s) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
   _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem prepare (b : Bool) (m : Memory) (live : runs make (atMake b m)) :
    Executes step preword (FirstPairRecord.start site b m) (prepared b m) := by
  apply (executes_append step firstSix lastSix _ _).2
  refine ⟨atSix b m, sixRun _, ?_⟩
  exact ⟨_,⟨trivial,rfl⟩,_,⟨live,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem motion (b : Bool) (m : Memory) :
    Executes step Coupling.motion (prepared b m) (atPair b m) :=
  sixRun _

theorem fresh : key ∉ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [key,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]

theorem chargePre : charge preword = {key} := by
  rw [preword,charge_append,show charge firstSix = ∅ from Coupling.cost.1,Finset.empty_union]
  simp [lastSix,t0,t1,t2,TickOrbit101.tick,TickOrbit101.phase,make,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,key,inlE]

theorem chargeAll : charge word = insert key keys := by
  change charge (preword.append Coupling.trial) = _
  rw [charge_append,chargePre,Coupling.cost.2.1,Finset.singleton_union]

theorem sizeAll : calibration gTwo (charge word) = 4 := by
  have original := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at original
  rw [chargeAll]
  change ((insert key keys).card : NNReal) = 4
  rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,original]
  norm_num

theorem served (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (openFirst : runs make (atMake b m)) (openPair : runs (writer site) (atPair b m)) :
    let x := FirstPairRecord.start site b m
    let y := prepared b m
    let z := finished b m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    WriterBoundary.ServesAt C hr (atPair b m) (written b m) ∧ satisfies C hr z ∧
    Executes step word x z ∧ charge sameWord.val.2 = keys ∧ charge word = insert key keys ∧
    (∀ ε, Price086.bill86 ε word = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,word⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,word.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y z
  have p := prepare b m openFirst
  have service := (FullLinkedService.service_iff C hc hr (atPair b m)).2 openPair
  have s : Executes step sameWord.val.2 y z :=
    (executes_append step Coupling.motion (writeServe site) _ _).2 ⟨_,motion b m,service.2.2.1⟩
  have whole : Executes step word x z := (executes_append step _ _ _ _).2 ⟨y,p,s⟩
  have original : InClass C gTwo y sameWord.val := by
    refine ⟨⟨z,s⟩,?_⟩
    change calibration gTwo (charge Coupling.trial) ≤ _
    rw [Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨Set.mem_singleton _,(Derivation.exactTask C hr).1,p,s,original,service,service.2.2.2.2.2.1,
    whole,Coupling.cost.2.1,chargeAll,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge word) = 4*ε
    rw [sizeAll,mul_comm]
  · change ((∃ v, Executes step word x v) ∧ calibration gTwo (charge word) ≤ _) ↔ _
    rw [sizeAll]
    exact and_iff_right ⟨_,whole⟩
  · intro h u
    simpa only [chargeAll] using Close124.fitsAfter C word whole u

end Seeker.Run128
