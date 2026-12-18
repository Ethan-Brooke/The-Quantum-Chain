/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_either_order_can_feed_either_of_the_two_installed_corner_preparations
title: Both orders reach each installed preparation with the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Both orders reach each installed preparation with the same three keys. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockOrdersAndTheTwoForwardCorners

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

open Seeker.Home263 (start)
open Seeker.FieldLap130 (afterLap)

theorem more (m : Memory) (t : Bool) :
    Executes step (finishLaps t) (cleared m false) (start m t false) := by
  cases t
  · exact (Home263.loopRun m false).1
  · have e : cleared m false = afterLap true (cleared m true) := rfl
    rw [e]
    exact (executes_append step (lap true) (lap false) _ _).mpr
      ⟨_,FieldLap130.run true _,FieldLap130.run false _⟩

theorem toBoth (m : Memory) (i t : Bool) :
    Executes step (toCorner m i t) (src m) (start m t false) ∧
    charge (toCorner m i t) = charge (Write259.toReset m false) := by
  have k : charge (finishLaps t) = ∅ := by
    cases t
    · exact (Home263.loopRun m false).2
    · rw [finishLaps,if_pos rfl,charge_append,FieldLap130.cost,FieldLap130.cost,
        Finset.union_empty]
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,restore m i,more m t⟩,by
    rw [toCorner,charge_append,joinedCost,k,Finset.union_empty]⟩

theorem cornerBill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    charge (cornerPath m i t) = keys ∧ charge (cornerTest m i t) = Fork240.fourKeys := by
  have a : charge (toCorner m i t) ⊆ keys :=
    (toBoth m i t).2.symm ▸ Probe262.prefixBound C hc hr m false
  constructor
  · rw [cornerPath,charge_append,Coupling.cost.2.1,Finset.union_eq_right.mpr a]
  · rw [cornerTest,charge_append,Fork240.probeCharge.1]
    exact Finset.union_eq_right.mpr (Finset.Subset.trans a (Finset.subset_insert _ _))

end Seeker.Order264
