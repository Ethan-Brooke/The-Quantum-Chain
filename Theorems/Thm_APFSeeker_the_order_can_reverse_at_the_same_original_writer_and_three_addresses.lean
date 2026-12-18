/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_order_can_reverse_at_the_same_original_writer_and_three_addresses
title: Both orders reach the identical original service start and designated carrier with the entire three key bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Both orders reach the identical original service start and designated carrier with the entire three key bill. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_after_the_first_knock_every_common_suffix_has_the_same_endpoint_and_price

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

theorem decompose : remaining = (nativeWord 0).append rest := by
  rw [remaining,rest,Word.append_assoc]

theorem resetFrom (s : Room) :
    Executes step clear (after 0 (captured s)) (s.1,Pair083.named83) := by
  have h := (Start256.restAt s).1
  rw [decompose,splitAfter (Knock132.nativeRuns 0 (captured s))] at h
  exact (executes_append step _ _ _ _).mpr ⟨_,h,Write259.resetPoint s⟩

theorem joinedCost (m : Memory) (i : Bool) :
    charge ((cross m i).append clear) = charge (Write259.toReset m false) := by
  rw [charge_append,(merge m i).2,clear,charge_append,Write259.toReset,
    charge_append,charge_append,(Gate258.leadRun m false).2,decompose,charge_append]
  simp only [Finset.union_assoc]

theorem restore (m : Memory) (i : Bool) :
    Executes step ((cross m i).append clear) (src m) (cleared m false) := by
  rw [splitAfter (merge m i).1,meet,Write259.capturedAt]
  exact resetFrom _

theorem homeLaunch (m : Memory) (i : Bool) :
    Executes step (toHome m i) (src m) (focused m false) := by
  rw [toHome,splitAfter (restore m i)]
  exact FieldLap130.run false _

theorem homeBill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    charge (home m i) = keys := by
  rw [home,toHome,charge_append,charge_append,joinedCost,FieldLap130.cost,
    Finset.union_empty,Coupling.cost.2.1]
  exact Finset.union_eq_right.mpr (Probe262.prefixBound C hc hr m false)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := focused m false
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toHome m i) (src m) x ∧ Source241.reaches C hr x ∧
    (six x).1.1 Write259.key = false ∧ (written x).1.1 Write259.key = true ∧
    history C hr (src m) (home m i) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,home m i⟩ ∧
    (agrees (arrive m i) ↔ savedBit m = i) := by
  intro x
  have o := Arrival255.original C hc hr m false
  have a := (Write259.reached C hc hr m false).1
  have w := (Write259.exactEntry C hc hr m false).2.1
  have e : Executes step (home m i) (src m) (ready x) :=
    (executes_append step _ _ _ _).mpr ⟨_,homeLaunch m i,a.2.1.1⟩
  have cost := homeBill C hc hr m i
  have p := Relative225.price C _ _ _ e _ cost 3 Fork240.basic
  exact ⟨o.1,o.2.1,o.2.2.1,homeLaunch m i,a,rfl,(w _).mpr rfl,
    ⟨e,a.2.1.2.1,cost,p⟩,p.2.1.mpr (Fork240.capacity C hc),Gate258.matchIff m i⟩

end Seeker.Order264
