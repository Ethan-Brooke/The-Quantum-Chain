/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_direct_and_delayed_parallel_capture_give_the_same_room_and_all_paid_futures
title: Making the parallel entry late can give the same entire endpoint and set of paid continuations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: Making the parallel entry late can give the same entire endpoint and set of paid continuations. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_preliminary_positive_test_excludes_the_blank_book_before_both_actions

set_option autoImplicit false

namespace Seeker.Prepare275

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)

theorem late (C : NNReal) (hc : 1 ≤ C) (m : Memory) (i : Bool) :
    history C (respects C hc) (src m) (full m false false i) (final m false i) (paid i) 5 := by
  obtain ⟨r,t⟩ := responseAt C hc m false i
  have en := (ask C hc m false false i _).mpr ⟨Or.inl rfl,r⟩
  have pay : charge (full m false false i) = paid i := (cost C hc m false false i)
  exact ⟨en,t,pay,Relative225.price C _ _ _ en _ pay 5 (Request274.count i)⟩

theorem early (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    history C (respects C hc) (src m) (full m true true true)
      (final m true true) (paid true) 5 := by
  obtain ⟨r,t⟩ := responseAt C hc m true true
  have en := (ask C hc m true true true _).mpr ⟨Or.inr ⟨rfl,rfl⟩,r⟩
  have pay : charge (full m true true true) = paid true := by
    rw [cost C hc,bill,if_pos rfl,paid,Finset.insert_idem]
  exact ⟨en,t,pay,Relative225.price C _ _ _ en _ pay 5 (Request274.count true)⟩

theorem finalGrid (x y : Room) (eq : x.1.2 = y.1.2) : (target x true).1.2 = (target y true).1.2 := by
  have same : (backHome (endRoom (atFirst (joined x) true))).1.2 =
      (backHome (endRoom (atFirst (joined y) true))).1.2 := by
    rw [Choice273.regroup,Choice273.regroup,eq]
  exact congrArg (TwoWaysGrid.madePairF site true) same

theorem identical (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    final m true true = final m false true := by
  have a := early C hc m
  have b := late C hc m true
  have fld (q : Bool) := (serve C hc (respects C hc) m q).2.2.2.2
  have marks (x : Room) : (target x true).2 = x.2 := rfl
  refine Prod.ext (Prod.ext ?_ (finalGrid _ _ ((fld true).trans (fld false).symm))) ?_
  · funext k
    apply Bool.eq_iff_iff.mpr
    rw [First224.bookLaw _ a.1,First224.bookLaw _ b.1,a.2.2.1,b.2.2.1]
  · unfold final
    rw [marks,marks]
    exact (equalMarks m).symm

theorem future (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo (src m) ⟨g,(full m true true true).append v⟩ ↔
    InClass C gTwo (src m) ⟨g,(full m false false true).append v⟩ := by
  rw [(early C hc m).2.2.2.2.2 v,(late C hc m true).2.2.2.2.2 v,identical C hc m]

end Seeker.Prepare275
