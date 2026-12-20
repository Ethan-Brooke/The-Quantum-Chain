/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_the_fourth_key_and_the_forward_pair_key_are_fresh_and_distinct
title: The selector and the outgoing pair use exactly the fourth and fifth addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The selector and the outgoing pair use exactly the fourth and fifth addresses. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerWayContactBetweenTheEarlyChoiceAndTheOriginalService

set_option autoImplicit false

namespace Seeker.Witness271

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

theorem fresh : (Sum.inl slot : Rec gTwo) ∉ keys ∧ (Sum.inl extra : Rec gTwo) ∉ four := by
  rw [four,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide

theorem amounts : calibration gTwo four = 4 ∧ calibration gTwo five = 5 := by
  have b := Fork240.basic
  change ((keys.card : Nat) : NNReal) = 3 at b
  have h : ((four.card : Nat) : NNReal) = 4 := by
    rw [four,Finset.card_insert_of_notMem fresh.1,Nat.cast_add,b]
    norm_num
  refine ⟨h,?_⟩
  change ((five.card : Nat) : NNReal) = 5
  rw [five,Finset.card_insert_of_notMem fresh.2,Nat.cast_add,h]
  norm_num

theorem routePrice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    charge (service m e) = four ∧ charge (checked m e) = five := by
  have s : charge carry = {Sum.inl slot} := by
    change keptFrag gTwo _ _ Pre128.t0 ∪ (keptFrag gTwo _ _ lower ∪
      (keptFrag gTwo _ _ Pre128.t1 ∪ (keptFrag gTwo _ _ Pre128.t2 ∪ charge (lap true)))) = _
    rw [FieldLap130.cost]
    simp [Pre128.t0,Pre128.t1,Pre128.t2,lower,keptFrag,TiedGrid.kf,inlE,slot]
  have r : charge (service m e) = four := by
    rw [service,launch,charge_append,charge_append,s,Coupling.cost.2.1,
      Finset.union_right_comm,Finset.union_eq_right.mpr (Home263.old C hc hr m true e),
      Finset.union_comm,Finset.singleton_union]
    rfl
  refine ⟨r,?_⟩
  rw [checked,charge_append,Fork240.probeCharge.1,Fork240.fourKeys,
    Finset.union_insert]
  rw [service,charge_append,Coupling.cost.2.1] at r
  rw [r]
  rfl

theorem priceNext : charge next = {Sum.inl extra} := by
  rw [next,charge_append,Source241.queryCost,(Fork240.finish Fork240.here).2,Finset.union_empty]

end Seeker.Witness271
