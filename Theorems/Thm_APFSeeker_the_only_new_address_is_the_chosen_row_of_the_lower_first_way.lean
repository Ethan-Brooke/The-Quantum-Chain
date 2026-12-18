/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_only_new_address_is_the_chosen_row_of_the_lower_first_way
title: The chosen lower corner record raises the whole service to exactly four keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The chosen lower corner record raises the whole service to exactly four keys. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AnEarlierWayTestAtTheLowerCorner262

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

theorem newKey (i : Bool) : probeKey i ∉ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases i <;> decide

theorem amount (i : Bool) : calibration gTwo (spent i) = 4 := by
  have three := Fork240.basic
  change ((keys.card : Nat) : NNReal) = 3 at three
  change (((insert (probeKey i) keys).card : Nat) : NNReal) = 4
  rw [Finset.card_insert_of_notMem (newKey i),Nat.cast_add,three]
  norm_num

theorem charges (b : Bool) :
    charge (moveBack b) = {probeKey b} ∧ charge (ask b) = {probeKey b} := by
  constructor
  · change keptFrag gTwo gTwo gTwo (gate b) ∪ charge ((lap true).append (lap false)) = _
    rw [charge_append,FieldLap130.cost,FieldLap130.cost,Finset.empty_union,Finset.union_empty]
    exact Finset.map_singleton _ _
  · change keptFrag gTwo gTwo gTwo (.grid _ (.rd (0,0) true bottom b)) ∪ ∅ = _
    rw [Finset.union_empty]
    exact Finset.map_singleton _ _

theorem prefixBound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    charge (toReset m i) ⊆ keys := by
  have h := Write259.price C hc hr m i
  rw [Write259.toRecord,charge_append,charge_append,charge_append] at h
  rw [← h]
  exact Finset.Subset.trans Finset.subset_union_left
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)

theorem bill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    charge (route m i) = spent i ∧ charge (checked m i) = spent i := by
  have k := prefixBound C hc hr m i
  have e : charge (route m i) = spent i := by
    rw [route,toStart,charge_append,charge_append,(charges i).1,Coupling.cost.2.1]
    change (charge (toReset m i) ∪ {probeKey i}) ∪ keys = insert (probeKey i) keys
    rw [Finset.union_right_comm,Finset.union_eq_right.mpr k,Finset.union_comm,Finset.singleton_union]
  refine ⟨e,?_⟩
  rw [checked,charge_append,e,(charges i).2]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))

end Seeker.Probe262
