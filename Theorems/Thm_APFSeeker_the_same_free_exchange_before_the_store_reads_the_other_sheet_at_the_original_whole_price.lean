/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_same_free_exchange_before_the_store_reads_the_other_sheet_at_the_original_whole_price
title: The second closing word reads the quarter-turned conjugate pairing at the same whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The second closing word reads the quarter-turned conjugate pairing at the same whole price. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSameExchangeBeforeThePhysicalProductStore

set_option autoImplicit false

namespace Seeker.Product311
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Receiver311 (moved move)

theorem mirrorRun (s : Room) : Executes step move s (moved s) := by
  rw [← Receiver311.effect]
  exact Return304.runOne _ _

theorem preserved {C : NNReal} {hr : Respects C} {s : Room} (h : satisfies C hr s) :
    satisfies C hr (moved s) := by
  intro t ht
  have ok := h t ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
  change j.val (moved s) = true
  rw [a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
    gTwo move s _ Receiver311.free (mirrorRun s) j.val j.property]
  exact ok

theorem mirrorPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    paid C hr x (w.append mirrorStore) (reflected s) ∧
      reading (reflected s) = opposite s := by
  obtain ⟨h,e⟩ := recordLive (moved s) (preserved p.2.2.1.1) none
  refine ⟨appendPaid p _ ?_ h ?_,e.trans (correct _)⟩
  · apply (executes_append step ..).mpr
    exact ⟨_,mirrorRun s,_,⟨trivial,rfl⟩,rfl⟩
  · rw [mirrorStore,charge_append,Receiver311.free,Finset.empty_union]
    exact storeCost _

theorem reflectedSigns (s : Room) :
    opposite s = times (signAt s 0) (swapSigns (signAt s 1)) :=
  multiply (moved s)

theorem otherSheet (s : Room) : opposite s = quarter (conjReading (joint s.2)) := by
  rw [reflectedSigns,joint,parts,parts]
  ext <;> simp [quarter,times,conjReading,productReading,pairM,signAt,swapSigns]

theorem mirrorIff {C : NNReal} {hr : Respects C} {x y s t : Room} {w v : Local}
    (p : paid C hr x w s) (q : paid C hr y v t) (g : s.1 = t.1) :
    future C x (w.append mirrorStore) = future C y (v.append mirrorStore) ↔
    opposite s = opposite t := by
  obtain ⟨l,a⟩ := mirrorPaid p
  obtain ⟨r,b⟩ := mirrorPaid q
  constructor
  · intro h
    exact a.symm.trans (((complete l r g).mp h).1.trans b)
  · intro h
    funext k u
    exact propext (forwardSuffix l r (storeAgrees (moved s) (moved t) g h) u)

end Seeker.Product311
