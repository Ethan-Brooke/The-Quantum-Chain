/-
APF research tree candidate, 2026-12-11
name: APFSeeker_the_home_writer_calibrates_each_addressed_probe_lap_on_the_existing_four_keys
title: A second lap and the native home writer distinguish the original two moves at the existing whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original receiver's full writer and keeper, the signed trial and the local field laps.
statement: Two laps along the same way re-open the native writer at home; one lap per way leaves no home field. This operational test retains the entire service and the existing four-key history, with separate execution and spent-union guards for any further word.
-/
import Theorems.Thm_APFSeeker_the_addressed_probe_records_exactly_the_selected_lap_on_each_original_launch

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (tickFirst tickSecond gainPair zeroJ)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys Room)
open Seeker.Pair083 (named83)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Return (satisfies)
open Seeker.Probe131
namespace Seeker.HomeProbe131

private theorem firstField (x : Room) : (afterLap true x).1.2 =
    tickFirst 0 (tickFirst 2 (tickFirst 1 x.1.2)) := rfl

private theorem twiceB (b : Bool) : (returned b false false).1.2 site site =
    (if b then (⟨0,0,-32,32⟩,⟨32,32,0,0⟩) else (⟨0,0,-32,-32⟩,⟨32,-32,0,0⟩)) := by
    change tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
      (tickSecond 1 (Match128.finished b named83).1.2))))) site site = _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel

private theorem both (b : Bool) : (returned b false true).1.2 site site = zeroJ := by
    change tickFirst 0 (tickFirst 2 (tickFirst 1 (tickSecond 0 (tickSecond 2
      (tickSecond 1 (Match128.finished b named83).1.2))))) site site = _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel

private theorem twiceA (b : Bool) : (returned b true true).1.2 site site =
    (if b then (⟨0,0,-32,32⟩,⟨32,32,0,0⟩) else (⟨0,0,-32,-32⟩,⟨32,-32,0,0⟩)) := by
    simp only [returned,after,firstField,Match128.finishedField128]
    cases b <;> decide +kernel

theorem home (b route choice : Bool) : (returned b route choice).1.2 site site =
    if route = choice then
      (if b then (⟨0,0,-32,32⟩,⟨32,32,0,0⟩) else (⟨0,0,-32,-32⟩,⟨32,-32,0,0⟩))
    else zeroJ := by
  cases route <;> cases choice
  · exact twiceB b
  · exact both b
  · have e : returned b true false = returned b false true :=
      (FieldLap130.lapsCommute (Match128.finished b named83)).symm
    rw [e]
    exact both b
  · exact twiceA b

theorem gate (b route choice : Bool) :
    runs (writer site) (returned b route choice) ↔ route = choice := by
  change gainPair false ((returned b route choice).1.2 site site) ≠ zeroJ ↔ _
  rw [home]
  cases b <;> cases route <;> cases choice <;> decide

theorem before (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route choice : Bool) :
    Executes step (returnWord route choice) (FirstPairRecord.start site b named83) (returned b route choice) ∧
    satisfies C hr (returned b route choice) := by
  obtain ⟨_,_,_,_,_,first,met,_,_,_,_⟩ := FieldLap130.named C hc hr b route
  exact ⟨(executes_append step (flightHistory route) (lap choice) _ _).2
      ⟨after b route,first,FieldLap130.run choice _⟩,FieldLap130.task C hr choice _ met⟩

theorem ledger (route choice : Bool) : charge (homeTest route choice) = insert Match128.key keys := by
  have writerBill : charge (writeServe site) = keys := bill_at_every_phase 0 site
  rw [homeTest,returnWord,flightHistory,charge_append,writerBill,charge_append,FieldLap130.cost,
    Finset.union_empty,charge_append,FieldLap130.cost,Finset.union_empty,Run128.chargeAll]
  exact Finset.union_eq_left.mpr (Finset.subset_insert _ _)

theorem wholeSize (route choice : Bool) : calibration gTwo (charge (homeTest route choice)) = 4 := by
  rw [ledger,← Run128.chargeAll]
  exact Run128.sizeAll

theorem serviceIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route choice : Bool) :
    let s := returned b route choice
    WriterBoundary.ServesAt C hr s (act (writer site) s) ↔ route = choice :=
  (FullLinkedService.service_iff C hc hr _).trans (gate b route choice)

theorem admitted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route choice : Bool) :
    let x := FirstPairRecord.start site b named83
    InClass C gTwo x ⟨gTwo,homeTest route choice⟩ ↔ route = choice ∧ 4 ≤ cap C gTwo := by
  intro x
  let s := returned b route choice
  have pre : Executes step (returnWord route choice) x s := (before C hc hr b route choice).1
  change ((∃ t,Executes step (homeTest route choice) x t) ∧ calibration gTwo (charge (homeTest route choice)) ≤ _) ↔ _
  rw [wholeSize]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨cut,prior,later⟩ := (executes_append step (returnWord route choice) (writeServe site) x t).mp h
    have eq := (Pair083.reached83 _ prior).symm.trans (Pair083.reached83 _ pre)
    rw [eq] at later
    obtain ⟨mid,step1,_⟩ := later
    exact (gate b route choice).mp step1.1
  · intro eq
    have served := (serviceIff C hc hr b route choice).mpr eq
    exact ⟨_,(executes_append step (returnWord route choice) (writeServe site) x _).mpr
      ⟨s,pre,served.2.2.1⟩⟩

theorem namedReturn (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route : Bool) :
    let x := FirstPairRecord.start site b named83
    let s := returned b route route
    let z := ServingMotion.finish (act (writer site) s)
    let w := homeTest route route
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared b named83) (Match128.finished b named83) ∧
    InClass C gTwo (Match128.prepared b named83) Derivation.sameWord.val ∧
    Executes step (returnWord route route) x s ∧ satisfies C hr s ∧
    WriterBoundary.ServesAt C hr s (act (writer site) s) ∧ Executes step w x z ∧ satisfies C hr z ∧
    charge w = insert Match128.key keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert Match128.key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x s z w
  obtain ⟨own,member,served,ad,_⟩ := FieldLap130.named C hc hr b route
  obtain ⟨prior,met⟩ := before C hc hr b route route
  have next := (serviceIff C hc hr b route route).mpr rfl
  have whole : Executes step w x z := (executes_append step (returnWord route route) (writeServe site) x z).2
    ⟨s,prior,next.2.2.1⟩
  refine ⟨own,member,served,ad,prior,met,next,whole,next.2.2.2.2.2.1,ledger route route,?_,
    (admitted C hc hr b route route).trans (and_iff_right rfl),?_⟩
  · intro ε
    change ε * calibration gTwo (charge (homeTest route route)) = _
    rw [wholeSize,mul_comm]
  · intro j u
    rw [← ledger route route]
    exact Close124.fitsAfter C w whole u

end Seeker.HomeProbe131
