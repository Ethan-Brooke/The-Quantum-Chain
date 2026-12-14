/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_ledger_statements_for_serial_rectangle_readings
title: Ledger in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Ledger160.lean and its original source and build records.
statement: Establishes ledger results for serial rectangle readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheLedgerForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.Ledger160

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6

open Seeker.Trial142 (context tick reached)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Word160

theorem fresh (r : Route) :
    pickupAddr r ∉ Receiver148.paid ∧ detectorAddr r ∉ six r := by
  unfold six Receiver148.paid
  rw [show Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl, ServingMotion.original_records]
  cases r <;> simp [detectorAddr,pickupAddr,detectorKey,pickupKey,detector,pickup,
    Receiver148.pickupAddr,Receiver148.detectorAddr,Receiver148.pickupKey,Receiver148.detectorKey,
    Receiver148.detector,Receiver148.pickup,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,inlE,inrE]

theorem price (r : Route) :
    calibration gTwo (six r) = 6 ∧ calibration gTwo (seven r) = 7 := by
  have old := Receiver148.costs.2
  change (Receiver148.paid.card : NNReal) = 5 at old
  constructor
  · change ((insert (pickupAddr r) Receiver148.paid).card : NNReal) = 6
    rw [Finset.card_insert_of_notMem (fresh r).1]; push_cast; rw [old]; norm_num
  · change ((insert (detectorAddr r) (six r)).card : NNReal) = 7
    rw [Finset.card_insert_of_notMem (fresh r).2]
    unfold six
    rw [Finset.card_insert_of_notMem (fresh r).1]; push_cast; rw [old]; norm_num

private theorem fragments (r : Route) :
    charge recordFirst = {Receiver148.detectorAddr} ∧ charge (transfer r) = ∅ ∧
    charge (scan r) = {pickupAddr r} ∧
    charge (closing r) = {detectorAddr r, Receiver148.detectorAddr} := by
  cases r <;>
    simp [recordFirst,transfer,laps,scan,leg,closing,Receiver148.make,Receiver148.read,pick,make,Word160.read,tick,
      charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,Receiver148.detectorAddr,
      Receiver148.detectorKey,pickupAddr,pickupKey,detectorAddr,detectorKey,inlE,context]

theorem charges (r : Route) (k : Fin 2) (old : charge (Knock132.wholeWord k) = Dispatch.keys) :
    charge (toPickup r k) = Receiver148.paid ∧ charge (toSecond r k) = six r ∧
    charge (full r k) = seven r := by
  obtain ⟨firstCharge,transferCharge,scanCharge,closeCharge⟩ := fragments r
  have atPickup : charge (toPickup r k) = Receiver148.paid := by
    simp only [toPickup,first,charge_append,firstCharge,transferCharge,old,Receiver148.charges.1]
    ext a; simp [Receiver148.paid]; tauto
  have atDetector : charge (toSecond r k) = six r := by
    rw [toSecond,charge_append,atPickup,scanCharge,Finset.union_comm,Finset.singleton_union]
    rfl
  refine ⟨atPickup,atDetector,?_⟩
  rw [full,charge_append,atDetector,closeCharge]
  ext a; simp [seven,six,Receiver148.paid]; tauto

theorem bookAtSample (r : Route) (z : StQ gTwo) :
    (sample r z).1.1.1 = Function.update (Function.update (Function.update z.1.1.1
      Receiver148.pickupKey true) Receiver148.detectorKey true) (pickupKey r) true := by
  have mid := (Receiver148.atCut z).1
  cases r <;> change Function.update (Function.update _ _ _) _ _ = _ <;> rw [mid] <;> rfl

theorem firstBit (r : Route) (z : StQ gTwo) :
    (sample r z).1.1.1 Receiver148.detectorKey = true := by
  have apart : Receiver148.detectorKey ≠ pickupKey r := by cases r <;> decide
  rw [bookAtSample,Function.update_of_ne apart,Function.update_self]

theorem book (r : Route) (z : StQ gTwo) :
    (finish r z).1.1.1 = Function.update (Function.update (Function.update (Function.update z.1.1.1
      Receiver148.pickupKey true) Receiver148.detectorKey true) (pickupKey r) true) (detectorKey r) true := by
  change Function.update (sample r z).1.1.1 (detectorKey r) true = _
  rw [bookAtSample]

theorem both (r : Route) (z : StQ gTwo) :
    (finish r z).1.1.1 Receiver148.detectorKey = true ∧ (finish r z).1.1.1 (detectorKey r) = true := by
  exact ⟨(Function.update_of_ne (different r) ..).trans (firstBit r z), Function.update_self ..⟩

private theorem tickMarks (n : Nat) (s : StQ (context n)) : (actQO (tick n) s).2 = s.2 := rfl

private theorem terminalMarks (r : Route) (s : StQ (context 19)) : (terminal r s).2 = s.2 := by
  simp only [terminal,tickMarks]
  rfl

private theorem secondMarks (r : Route) (s : StQ (context 14)) : (atSecond r s).2 = s.2 := by
  simp only [atSecond,tickMarks]
  rfl

private theorem lapMarks (r : Route) (s : StQ (context 14)) : (afterLaps r s).2 = s.2 := by
  cases r with
  | near => rfl
  | across =>
      exact (tickMarks 19 _).trans ((tickMarks 18 _).trans ((tickMarks 17 _).trans
        ((tickMarks 16 _).trans ((tickMarks 15 _).trans (tickMarks 14 s)))))

private theorem arrivalMarks (r : Route) (s : StQ (context 13)) : (arrived r s).2 = s.2 :=
  (lapMarks r (actQO (tick 13) s)).trans (tickMarks 13 s)

private theorem makeMarks (s : StQ (context 13)) : (actQO Receiver148.make s).2 = s.2 := rfl

private theorem writtenMarks (z : StQ gTwo) : (written z).2 = z.2 :=
  (makeMarks (Receiver148.cut z)).trans (Receiver148.atCut z).2

private theorem keptMarks (r : Route) (z : StQ gTwo) : (finish r z).2 = z.2 :=
  (terminalMarks r (sample r z)).trans
    ((secondMarks r (arrived r (written z))).trans ((arrivalMarks r (written z)).trans (writtenMarks z)))

theorem task (r : Route) (z : StQ gTwo) (C : NNReal) (hr : Respects C)
    (original : Return.satisfies C hr (z.1.1,z.2)) :
    Return.satisfies C hr ((finish r z).1.1,(finish r z).2) := by
  intro t ht
  have required := original t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (z.1.1,z.2) = true at required
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | rest
  · subst d
    change (finish r z).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [book]
    rw [Function.update_of_ne (by simp [detectorKey,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [pickupKey,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [Receiver148.detectorKey,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [Receiver148.pickupKey,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact required
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (finish r z).2 = true
    rw [keptMarks]
    exact required

end Seeker.Ledger160
