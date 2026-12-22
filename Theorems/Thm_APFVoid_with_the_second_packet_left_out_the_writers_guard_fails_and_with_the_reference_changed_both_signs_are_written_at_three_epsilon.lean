/-
name: APFVoid_with_the_second_packet_left_out_the_writers_guard_fails_and_with_the_reference_changed_both_signs_are_written_at_three_epsilon
title: With the second packet left out the writer's guard fails, and with the reference changed both signs are written at three epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With no second packet the modulator settles, copies and knocks, all six service ticks run, and the writer's own guard fails.
 2. A write at home before the flight changes the reference. Then zero or two turns of both rings write -4 and +4, with the
    full task, at three epsilon.
note: So the two signed values alone do not certify the preparation asked for. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheKeptJointOfWriter093AndTheEarlyHomeWriteAsAControl
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

namespace Astra.FixedControls093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writer writeServe)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortGate093

theorem zeroStops {x : Room} (z : writerAt 2 x.1.2 = zeroJ) :
    Executes step Seeker.Coupling.motion x (atSix91 x) ∧
    (¬ runs (writer site) (atSix91 x)) ∧ ¬ ∃ y, Executes step sameWord.val.2 x y := by
  refine ⟨(sixRuns91 _ _).1.mpr rfl,fun opened => opened z,?_⟩
  rintro ⟨y,go⟩
  obtain ⟨t,moved,_,wrote,_⟩ := (executes_append step Seeker.Coupling.motion (writeServe site) _ _).1 go
  obtain rfl := (sixRuns91 x t).1.mp moved
  exact wrote.1 z

/-- The original modulator preparation runs. The zero occurs at the actual writer. -/
theorem omitted (m : Memory) (side : Fin 2) :
    let t := ready side (start m)
    Executes step (prepare side) (start m) t ∧ charge (prepare side) ⊆ keys ∧
    t.1.2 = seed ∧ writerAt 2 t.1.2 = kept 0 ∧
    Executes step Seeker.Coupling.motion t (atSix91 t) ∧
    (¬ runs (writer site) (atSix91 t)) ∧ ¬ ∃ y, Executes step sameWord.val.2 t y := by
  obtain ⟨_,h⟩ := prepared (start m)
  have g : (ready side (start m)).1.2 = seed := congrArg Prod.snd (h side).2.2.1
  have z := (congrArg (writerAt 2) g).trans immediate
  exact ⟨(h side).1,(h side).2.1,g,z,zeroStops z⟩

private theorem earlyPrice : charge (Word.single (writer site)) ⊆ keys := by
  change ({TiedGrid.pairRec (0,0) site false} : Finset TiedGrid.Rc).map (inlE gTwo) ∪ ∅ ⊆ _
  rw [Finset.union_empty,show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  exact Finset.subset_union_left

theorem firstWrite (m : Memory) :
    Executes step (Word.single (writer site)) (start m) (early (start m)) ∧
    (early (start m)).1.2 = earlyField := by
  have homeEq : seed site site = FirstPairRecord.rawJoint false := by decide +kernel
  have opened : runs (writer site) (start m) := by
    change gainPair false (seed site site) ≠ zeroJ
    rw [homeEq]; decide +kernel
  refine ⟨⟨_,⟨opened,rfl⟩,rfl⟩,?_⟩
  exact congrArg (fun j => onlyAtJ site site (gainPair false j)) homeEq

set_option cbv.warning false in
private theorem earlyResponse : writerAt 2 earlyField = kept (-4) := by decide_cbv

theorem signedControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (positive : Bool) :
    let t := cut positive m
    let w := (control positive).append sameWord.val.2
    Executes step (control positive) (start m) t ∧
    t.1.2 site (port93 false) = zeroJ ∧ t.1.2 site (port93 true) = zeroJ ∧
    t.1.2 site site ≠ FirstPairRecord.rawJoint false ∧
    writerAt 2 t.1.2 = kept (signed positive) ∧
    Executes step w (start m) (finish t) ∧ InClass C gTwo (start m) ⟨gTwo,w⟩ ∧
    Seeker.Return.satisfies C hr (finish t) ∧ charge w = keys ∧
    ∀ ε, Seeker.Price086.bill86 ε w = 3*ε := by
  have e := firstWrite m
  let k := turnsFor positive
  let t := cut positive m
  have pre : Executes step (control positive) (start m) t :=
    (executes_append step _ _ _ _).2 ⟨_,e.1,(spin k _).1⟩
  have grid : t.1.2 = turnField^[k] earlyField :=
    ((spin k _).2.2).trans (congrArg (turnField^[k]) e.2)
  have erased (s : Bool) : t.1.2 site (port93 s) = zeroJ := by
    rw [grid,evalTurn]; cases s <;> cases positive <;> decide +kernel
  have changed : t.1.2 site site ≠ FirstPairRecord.rawJoint false := by
    rw [grid,evalTurn]; cases positive <;> decide +kernel
  have response : writerAt 2 t.1.2 = kept (signed positive) := by
    rw [grid,filterTurn,earlyResponse]; cases positive <;> decide +kernel
  have live : writerAt 2 t.1.2 ≠ zeroJ := by rw [response]; cases positive <;> decide +kernel
  have svc := service C hr t live
  have full : Executes step ((control positive).append sameWord.val.2) (start m) (finish t) :=
    (executes_append step _ _ _ _).2 ⟨_,pre,svc.1⟩
  have fee : charge (control positive) ⊆ keys := by
    rw [control,charge_append]; exact Finset.union_subset earlyPrice (spin k (start m)).2.1
  have total : charge ((control positive).append sameWord.val.2) = keys := by
    change charge ((control positive).append Seeker.Coupling.trial) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr fee]
  exact ⟨pre,erased false,erased true,changed,response,full,⟨⟨_,full⟩,by
    change calibration gTwo (charge ((control positive).append sameWord.val.2)) ≤ cap C gTwo
    rw [total]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,
    svc.2,total,Seeker.Service097.priced97 _ total⟩

end Astra.FixedControls093
