/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_known_memory_trial_executes_both_original_services_at_their_named_finishes
title: Both trial 091 histories serve at their original writer and keeper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Record 161 typed end v2, the original named trial in row 642, and the original linked server.
status: Theorems on the prescribed raw memory of the reached six-tick cut.
statement: The compensated and control histories serve the full task at their respective named finishes,
 and each entire history has the same three-key charge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_knock_trial_has_an_exact_profile_test_and_serves_with_its_original_bill
import Definitions.Def_APFSeeker_TheReachedCutsAndServingWordOfTrial091
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFPaper6 APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open APFPaper6.TwoWaysGrid (gainPair zeroJ)
open APFOne.LoadedInlet (fly)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Marks101 (source101)
open Seeker.Return099 (prefix99)
open Seeker.Lineage091 (atSix91 twiceWhole91 nextSix91 wholeHome91 homeFilter91)
open Seeker.Lineage092 (filterInput92)
open Seeker.Compensated105 (turned)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Endpoints105

/-- At any room the original six grid ticks and their opposed filter commute with the unit turn. -/
theorem filterAtTurn (x : Room) :
    filterInput92 (turned x) = CornerScalar.joint (0,1) (filterInput92 x) := by
  have move (F : TwoWaysGrid.JField) :
      fly (CornerScalar.field (0,1) F) = CornerScalar.field (0,1) (fly F) := by
    simp only [fly,(CornerScalar.tick (0,1) _ _).2]
  change gainPair false (fly (fly (CornerScalar.field (0,1) x.1.2)) site site) =
    CornerScalar.joint (0,1) (gainPair false (fly (fly x.1.2) site site))
  rw [move,move]
  exact CornerScalar.project (0,1) false _

/-- The entire writer room and the subsequent keeper finish each inherit the unit turn. -/
theorem writeAndFinish (x : Room) :
    writerAt (turned x) = turned (writerAt x) ∧ endAt (turned x) = turned (endAt x) := by
  have grid := (congrArg (TwoWaysGrid.onlyAtJ site site) (filterAtTurn x)).trans
    (CornerScalar.localized (0,1) site site (filterInput92 x))
  exact ⟨Prod.ext (Prod.ext rfl grid) rfl,Prod.ext (Prod.ext rfl grid) rfl⟩

/-- These conclusions use the original named trial of row 642. The final writer is the
concrete application of its filter after the second six-tick flight. -/
theorem control (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let launch := start site b named83
    Executes step twiceWhole91 launch (endAt source101) ∧ satisfies C hr (endAt source101) ∧
    InClass C gTwo launch ⟨gTwo,twiceWhole91⟩ ∧ charge twiceWhole91 = keys ∧
    ∀ ε, bill86 ε twiceWhole91 = 3 * ε := by
  intro launch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,run,ad,priced,bill⟩ :=
    Seeker.Lineage091.namedReturn91 C hc hr b
  exact ⟨run,task,ad,priced,bill⟩

end Seeker.Endpoints105

namespace Seeker.Compensated105

/-- A compensated quarter turn precedes the unchanged second service. The prefix starts at
the original named launch and the complete history keeps all three and only those keys. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let launch := start site b named83
    let y := turned source101
    let w := Seeker.Endpoints105.writerAt y
    let e := Seeker.Endpoints105.endAt y
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step prefix99 launch source101 ∧ Executes step (turnFixed source101.2) source101 y ∧
    step gTwo gTwo (writer site) (atSix91 y) w ∧ Executes step (pKeepTwo site).val.2 w e ∧
    InClass C gTwo y sameWord.val ∧ Executes step sameWord.val.2 y e ∧
    satisfies C hr e ∧ Executes step fullWord launch e ∧ InClass C gTwo launch ⟨gTwo,fullWord⟩ ∧
    charge fullWord = keys ∧ ∀ ε, bill86 ε fullWord = 3 * ε := by
  intro launch y w e
  obtain ⟨actual,member,_,_,first,_,_,_,_,_,_,flight,_⟩ :=
    Seeker.Lineage091.namedReturn91 C hc hr b
  have preRun : Executes step prefix99 launch source101 :=
    (executes_append step _ _ _ _).2 ⟨_,first,flight⟩
  have rotated : Executes step (turnFixed source101.2) source101 y := (fixedSectorIff _ _).2 rfl
  have home : filterInput92 y ≠ zeroJ := by
    change filterInput92 (turned source101) ≠ _
    rw [Seeker.Endpoints105.filterAtTurn, show filterInput92 source101 = wholeHome91 from (homeFilter91 named83).1]
    decide +kernel
  obtain ⟨write,keep,ad,go,task⟩ := Seeker.Endpoints105.service C hc hr y home
  have allRun : Executes step fullWord launch e :=
    (executes_append step _ _ _ _).2 ⟨_,preRun,(executes_append step _ _ _ _).2 ⟨_,rotated,go⟩⟩
  have prefixCost : charge prefix99 = keys := by
    calc
      charge prefix99 = charge Seeker.Coupling.trial ∪ charge nextSix91 :=
        charge_append Seeker.Coupling.trial nextSix91
      _ = keys := by rw [Seeker.Coupling.cost.2.1,(Seeker.Lineage091.sixRuns91 source101 source101).2,
          Finset.union_empty]
  have allCost : charge fullWord = keys := by
    calc
      charge fullWord = charge prefix99 ∪ charge ((turnFixed source101.2).append Seeker.Coupling.trial) :=
        charge_append prefix99 ((turnFixed source101.2).append Seeker.Coupling.trial)
      _ = keys := by rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr (turnKeys _),
          prefixCost,Finset.union_self]
  have total : InClass C gTwo launch ⟨gTwo,fullWord⟩ := by
    refine ⟨⟨_,allRun⟩,?_⟩
    change calibration gTwo (charge fullWord) ≤ _
    rw [allCost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨actual,member,preRun,rotated,write,keep,ad,go,task,allRun,total,allCost,
    Seeker.Service097.priced97 _ allCost⟩

end Seeker.Compensated105
