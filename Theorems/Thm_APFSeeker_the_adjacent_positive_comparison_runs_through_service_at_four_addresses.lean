/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_adjacent_positive_comparison_runs_through_service_at_four_addresses
title: The actual adjacent comparison retains its row through the original service and reread at whole cost four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: The actual adjacent comparison retains its row through the original service and reread at whole cost four. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_early_probe_and_knock_reach_the_same_launch_as_the_paid_late_probe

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

theorem sampleCost (j : Bool) :
    charge (sample j) = {Probe262.probeKey j} := by
  change keptFrag gTwo gTwo gTwo (gate j) ∪ ∅ = _
  rw [Finset.union_empty]
  exact Finset.map_singleton _ _

theorem filterCost (m : Memory) (i : Bool) :
    charge (filtered i (savedBit m) i) = charge (Probe262.toStart m i) := by
  have k : charge (sample i) = charge (Probe262.moveBack i) :=
    (sampleCost i).trans (Probe262.charges i).1.symm
  have l : charge turnBack = ∅ := by
    rw [turnBack,charge_append,FieldLap130.cost,FieldLap130.cost,Finset.empty_union]
  simp only [filtered,listen,Probe262.toStart,Write259.toReset,lead,charge_append,k,l,
    Finset.union_empty]
  ac_rfl

theorem laterCost (m : Memory) (i : Bool) :
    charge (lateStart m i) = charge (Probe262.toStart m false) := by
  have k : charge (sample false) = charge (Probe262.moveBack false) :=
    (sampleCost false).trans (Probe262.charges false).1.symm
  have l : charge turnBack = ∅ := by
    rw [turnBack,charge_append,FieldLap130.cost,FieldLap130.cost,Finset.empty_union]
  simp only [lateStart,Probe262.toStart,Write259.toReset,clear,decompose,charge_append,k,l,
    (merge m i).2,(Gate258.leadRun m false).2,Finset.union_empty]
  ac_rfl

theorem carry (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (v : W)
    (go : Executes step v (src m) (Probe262.start m i))
    (k : charge v = charge (Probe262.toStart m i)) :
    let x := Probe262.start m i
    let y := ready x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (six x).1.1 Write259.key = false ∧ (written x).1.1 Write259.key = true ∧
    (written x).1.1 (Probe262.address i) = true ∧
    Return.cls C (written x) ≠ (alignTwo C hr site).carrier ∧
    history C hr (src m) (v.append Coupling.trial) y (spent i) 4 ∧
    Executes step (ask i) y y ∧
    history C hr (src m) ((v.append Coupling.trial).append (ask i)) y (spent i) 4 := by
  intro x y
  obtain ⟨a,b,c,_,ad,h,p,f,j,u,r,t⟩ := Probe262.named C hc hr m i
  have e : Executes step (v.append Coupling.trial) (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨_,go,h.1⟩
  have er : Executes step ((v.append Coupling.trial).append (ask i)) (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨_,e,r⟩
  have bill : charge (v.append Coupling.trial) = spent i := by
    rw [charge_append,k,← charge_append]
    exact u.2.2.1
  have billR : charge ((v.append Coupling.trial).append (ask i)) = spent i := by
    rw [charge_append,bill,(Probe262.charges i).2]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have paid : Probe262.probeKey i ∈ charge v := by
    rw [k,Probe262.toStart,charge_append,(Probe262.charges i).1]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have witness : Executes step ((v.append Coupling.motion).append Write259.make)
      (src m) (written x) :=
    (executes_append step _ _ _ _).mpr ⟨six x,
      (executes_append step _ _ _ _).mpr ⟨x,go,Run128.sixRun x⟩,_,p,rfl⟩
  have used : Probe262.probeKey i ∈ charge ((v.append Coupling.motion).append Write259.make) := by
    rw [charge_append,charge_append]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ paid)
  obtain ⟨bit,neq,_⟩ := Probe262.permanently C hc hr witness i used
  exact ⟨a,b,c,ad,h,p,f,j,bit,neq,
    ⟨e,h.2.1,bill,Relative225.price C _ _ _ e _ bill 4 (Probe262.amount i)⟩,r,
    ⟨er,h.2.1,billR,Relative225.price C _ _ _ er _ billR 4 (Probe262.amount i)⟩⟩

end Seeker.Order264
