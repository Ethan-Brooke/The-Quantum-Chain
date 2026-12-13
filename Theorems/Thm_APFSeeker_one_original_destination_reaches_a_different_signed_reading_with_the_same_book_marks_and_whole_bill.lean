/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_one_original_destination_reaches_a_different_signed_reading_with_the_same_book_marks_and_whole_bill
title: A native phase control changes the signed arrival at fixed complete memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Original B06 grid and retained marks, Seeker 105 and 134, Paper 24 Supplement v1.5 and Paper 1 whole-word continuation.
statement: At two cuts of one executed original history the first port differs, with identical entire book and mark memory, the same profile, the full service task and identical four-key resource.
-/
import Definitions.Def_APFSeeker_TheNamedFourLapDestinationAndItsKnownMemoryTest
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Match128 (word key)
open Seeker.Field134 (port)
open Seeker.Return (satisfies)
namespace Seeker.Destination135

theorem turnAtPort (x : Room) :
    port (Compensated105.turned x).1.2 = (-(port x.1.2).2,(port x.1.2).1) := by
  apply Prod.ext <;>
    simp [port,Compensated105.turned,CornerScalar.state,CornerScalar.field,
      CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

theorem values :
    port base.1.2 = (-1024,-512) ∧ port mate.1.2 = (512,-1024) := by
  have h : port base.1.2 = (-1024,-512) := CountedCrossing134.measuredPair.1
  exact ⟨h,by rw [mate,turnAtPort,h]; decide⟩

theorem sameTask (C : NNReal) (hr : Respects C) (x : Room) (met : satisfies C hr x) :
    satisfies C hr (Compensated105.turned x) := by
  intro t ht
  have first := met t ht
  change t.val (APFB01.physicalClass _ (CornerScalar.state (0,1) x)) = _
  rw [CornerScalar.physical C (0,1) (by decide)]
  exact first

theorem twoCuts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared false Pair083.named83) servedCut ∧
    InClass C gTwo (Match128.prepared false Pair083.named83) Derivation.sameWord.val ∧
    charge Derivation.sameWord.val.2 = keys ∧ satisfies C hr servedCut ∧
    Executes step baseWord launch base ∧ Executes step control base mate ∧
    Executes step mateWord launch mate ∧ satisfies C hr base ∧ satisfies C hr mate ∧
    port base.1.2 = (-1024,-512) ∧ port mate.1.2 = (512,-1024) ∧
    mate.1.1 = base.1.1 ∧ mate.2 = base.2 ∧ InClass C gTwo mate = InClass C gTwo base ∧
    charge baseWord = insert key keys ∧ charge mateWord = insert key keys ∧
    (∀ ε, Price086.bill86 ε baseWord = 4*ε ∧ Price086.bill86 ε mateWord = 4*ε) ∧
    (InClass C gTwo launch ⟨gTwo,baseWord⟩ ↔ 4 ≤ cap C gTwo) ∧
    (InClass C gTwo launch ⟨gTwo,mateWord⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo launch ⟨j,baseWord.append u⟩ ↔
      (∃ v, Executes step u base v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo launch ⟨j,mateWord.append u⟩ ↔
      (∃ v, Executes step u mate v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨own,mem,serves,ad,mets,_,baseRun,met,three,paid,bill,fit,future⟩ :=
    NativeFlight134.named C hc hr false
  obtain ⟨next,book,marks,_,profiles,_⟩ := Compensated105.fixedSector base.2 base rfl
  have run' : Executes step mateWord launch mate :=
    (executes_append step baseWord control launch mate).2 ⟨_,baseRun,next⟩
  have paid' : charge mateWord = insert key keys := by
    rw [mateWord,charge_append,show charge baseWord = insert key keys from paid]
    exact Finset.union_eq_left.mpr ((Compensated105.turnKeys _).trans (Finset.subset_insert _ _))
  have size : calibration gTwo (charge mateWord) = 4 := by
    rw [paid',← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨own,mem,serves,ad,three,mets,baseRun,next,run',met,sameTask C hr _ met,
    values.1,values.2,book,marks,profiles C,paid,paid',?_,fit,?_,@future,?_⟩
  · intro ε
    exact ⟨bill ε,by change ε * calibration gTwo (charge mateWord) = _; rw [size,mul_comm]⟩
  · change ((∃ t, Executes step mateWord launch t) ∧ calibration gTwo (charge mateWord) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,run'⟩
  · intro j u
    rw [← paid']
    exact Close124.fitsAfter C mateWord run' u

end Seeker.Destination135
