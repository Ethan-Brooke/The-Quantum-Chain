/-
APF Foundation Ledger — reconstruction candidate, 2026-12-10.
name: APFSeeker_the_two_knock_trial_has_an_exact_profile_test_and_serves_with_its_original_bill
title: The two-knock continuation test on arbitrary rooms and the guarded original trial with its entire bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325 item 1. Trial 091 and Seeker 106, Seeker 109A, Builder 521 and 524, and the Paper 1 Supplement occupancy formulation.
status: Result on the supplied original OneWorld.
statement: The four-class rule is evaluated at the reached cut. Each option executes the same serving process, meets the whole carried task, and pays three keys. Any further word must execute from that finish and fit their joint resource.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockTrialAndItsOriginalServingCuts
import Theorems.Thm_APFSeeker_the_original_serving_word_runs_on_the_twice_knocked_designated_occupant
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open APFPaper6.TwoWaysGrid (gainPair zeroJ)
open APFOne.LoadedInlet (fly)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Lineage091 (atSix91 nextSix91 sixRuns91 homeFilter91 wholeHome91)
open Seeker.Lineage092 (filterInput92)
open Seeker.Double106 (afterTwo twice)

namespace Seeker.Endpoints105

/-- The original six ticks, writer and keeper issue at the stated boundaries on any open input. -/
theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (home : filterInput92 x ≠ zeroJ) :
    step gTwo gTwo (writer site) (atSix91 x) (writerAt x) ∧
    Executes step (pKeepTwo site).val.2 (writerAt x) (endAt x) ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (endAt x) ∧
    satisfies C hr (endAt x) := by
  have flight : Executes step Seeker.Coupling.motion x (atSix91 x) :=
    (Seeker.Lineage091.sixRuns91 x (atSix91 x)).1.mpr rfl
  have srv := (FullLinkedService.service_iff C hc hr (atSix91 x)).2 home
  have wr : step gTwo gTwo (writer site) (atSix91 x) (writerAt x) := srv.2.1
  have paid : (writerAt x).1.1 (pairKey site) = true := by
    change Function.update x.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have kp := (ServingMotion.executes_iff site (writerAt x) (endAt x)).2 ⟨paid,rfl⟩
  have run : Executes step sameWord.val.2 x (endAt x) :=
    (executes_append step _ _ _ _).2 ⟨_,flight,_,wr,kp⟩
  have ad : InClass C gTwo x sameWord.val := by
    refine ⟨⟨_,run⟩,?_⟩
    change calibration gTwo (charge Seeker.Coupling.trial) ≤ _
    rw [Seeker.Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨wr,kp,ad,run,srv.2.2.2.2.2.1⟩

end Seeker.Endpoints105

namespace Seeker.Operational106

/-- At the double-knock endpoint mark values are an exact criterion for equality
of continuation profiles, even when the literal raw memory is different. -/
theorem profileIff (C : NNReal) (x : Room) :
    InClass C gTwo (afterTwo x) = InClass C gTwo x ↔ sameValues (afterTwo x) x := by
  refine ⟨?_,?_⟩
  · intro eqp
    constructor
    · intro i
      fin_cases i <;> rfl
    · intro j
      have b := (Seeker.Families090.cellTestRuns90 C (afterTwo x) j).symm.trans
        ((congrFun eqp ⟨gTwo,Seeker.Families090.cellTest90 j⟩).to_iff.trans
          (Seeker.Families090.cellTestRuns90 C x j))
      exact Bool.eq_iff_iff.mpr b
  intro vals
  have agree : ReturnTest.agrees (afterTwo x) (CornerScalar.state (-1,0) x) :=
    ⟨Prod.ext rfl (Seeker.Ring109.actualNegative x),vals⟩
  exact (ReturnTest.agree_gives_same_profile C _ _ agree).trans
    (CornerScalar.profile C (-1,0) (by decide) x)

private theorem selection (m : Memory) (hit : Bool) :
    Executes step (action hit) (cut m) (inlet m hit) ∧ charge (action hit) ⊆ keys := by
  cases hit
  · exact ⟨rfl,Finset.empty_subset _⟩
  · exact ⟨(Seeker.Ring109.twoKnocks109 (0,0) (cut m)).1,Seeker.Ring109.twoKnockKeys⟩
private theorem filterAfter (x : Room) :
    filterInput92 (afterTwo x) = CornerScalar.joint (-1,0) (filterInput92 x) := by
  change gainPair false (fly (fly ((act knock (act knock x)).1.2)) site site) = _
  rw [Seeker.Ring109.actualNegative x]
  simp only [fly,(CornerScalar.tick (-1,0) _ _).2]
  exact CornerScalar.project (-1,0) false _

private theorem canWrite (m : Memory) (hit : Bool) :
    filterInput92 (inlet m hit) ≠ APFPaper6.TwoWaysGrid.zeroJ := by
  cases hit
  · exact (homeFilter91 m).2
  · change filterInput92 (afterTwo (cut m)) ≠ _
    rw [filterAfter,
      show filterInput92 (cut m) = wholeHome91 from (homeFilter91 m).1]
    decide +kernel

private theorem prefixPrice : charge Seeker.Return099.prefix99 ⊆ keys := by
  change charge (Seeker.Coupling.trial.append nextSix91) ⊆ keys
  rw [charge_append,(sixRuns91 (cut Seeker.Pair083.named83) (cut Seeker.Pair083.named83)).2,Finset.union_empty]
  exact Seeker.Coupling.cost.2.1.le

/-- Both alternatives start from the same original launch, run the same first
service and its six free ticks, then the same second original service. -/
theorem namedService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side hit : Bool) (m : Memory) :
    let initial := start site side m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo initial sameWord.val ∧ Executes step sameWord.val.2 initial (flatFinish m) ∧
    satisfies C hr (flatFinish m) ∧ Executes step Seeker.Return099.prefix99 initial (cut m) ∧
    Executes step (action hit) (cut m) (inlet m hit) ∧
    step gTwo gTwo (writer site) (atSix91 (inlet m hit)) (written m hit) ∧
    InClass C gTwo (inlet m hit) sameWord.val ∧
    Executes step sameWord.val.2 (inlet m hit) (finish m hit) ∧ satisfies C hr (finish m hit) ∧
    Executes step (history hit) initial (finish m hit) ∧
    InClass C gTwo initial ⟨gTwo,history hit⟩ ∧ charge (history hit) = keys ∧
    ∀ ε, bill86 ε (history hit) = 3*ε := by
  intro initial
  obtain ⟨actual,member,adFirst,_,_,first,_,taskFirst,_,_⟩ :=
    Seeker.Service097.serves97 C hc hr side m m (.nil _) rfl (Finset.empty_subset _)
  have pre : Executes step Seeker.Return099.prefix99 initial (cut m) :=
    (executes_append step _ _ _ _).mpr ⟨_,first,(sixRuns91 _ _).1.mpr rfl⟩
  obtain ⟨op,small⟩ := selection m hit
  obtain ⟨write,_,ad,run,task⟩ := Seeker.Endpoints105.service C hc hr (inlet m hit) (canWrite _ _)
  have all : Executes step (history hit) initial (finish m hit) :=
    (executes_append step _ _ _ _).mpr ⟨_,pre,(executes_append step _ _ _ _).mpr ⟨_,op,run⟩⟩
  have price : charge (history hit) = keys := by
    rw [history,charge_append,charge_append,Seeker.Coupling.cost.2.1,
      Finset.union_eq_right.mpr small,Finset.union_eq_right.mpr prefixPrice]
  refine ⟨actual,member,adFirst,first,taskFirst,pre,op,write,ad,run,task,all,⟨⟨_,all⟩,?_⟩,
    price,Seeker.Service097.priced97 _ price⟩
  change calibration gTwo (charge (history hit)) ≤ cap C gTwo
  rw [price]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
theorem future (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side hit : Bool) (m : Memory)
    {h : APFOne.Ctx} (u : Word Fr gTwo h) :
    InClass C gTwo (start site side m) ⟨h,(history hit).append u⟩ ↔
      (∃ z, Executes step u (finish m hit) z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,run,_,price,_⟩ := namedService C hc hr side hit m
  exact Seeker.Ring109.suffixAfterThreeKeys C _ run price u

/-- At any original room the two-knock continuation comparison holds exactly for the two selected ring readings. -/
theorem classifiedProfiles (C : NNReal) (x : Room) :
    let fixedStates : List APFPaper5.K1.SideAndRing.St :=
      [(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))]
    InClass C gTwo (Seeker.Double106.afterTwo x) = InClass C gTwo x ↔
      readsCell (firstOf x.2) ∈ fixedStates ∧ readsCell (secondOf x.2) ∈ fixedStates := by
  exact (Seeker.Operational106.profileIff C x).trans (Seeker.Ring109.pairedFixed109 _ x)

/-- Both choices serve from the very cut classified above. The last clause tests the suffix at its reached finish and counts the complete prefix. -/
theorem classifiedService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side hit : Bool) (m : Memory) {h : APFOne.Ctx} (u : Word Fr gTwo h) :
    let fixedStates : List APFPaper5.K1.SideAndRing.St :=
      [(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))]
    let initial := start site side m
    (InClass C gTwo (inlet m true) = InClass C gTwo (cut m) ↔
      readsCell (firstOf (cut m).2) ∈ fixedStates ∧ readsCell (secondOf (cut m).2) ∈ fixedStates) ∧
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo initial sameWord.val ∧ Executes step sameWord.val.2 initial (flatFinish m) ∧
    satisfies C hr (flatFinish m) ∧
    Executes step Seeker.Return099.prefix99 initial (cut m) ∧
    Executes step (Seeker.Operational106.action hit) (cut m) (inlet m hit) ∧
    step gTwo gTwo (writer site) (Seeker.Lineage091.atSix91 (inlet m hit)) (Seeker.Operational106.written m hit) ∧
    InClass C gTwo (inlet m hit) sameWord.val ∧
    Executes step sameWord.val.2 (inlet m hit) (finish m hit) ∧ satisfies C hr (finish m hit) ∧
    Executes step (history hit) initial (finish m hit) ∧
    InClass C gTwo initial ⟨gTwo,history hit⟩ ∧ charge (history hit) = keys ∧
    (∀ ε, bill86 ε (history hit) = 3*ε) ∧
    (InClass C gTwo initial ⟨h,(history hit).append u⟩ ↔
      (∃ z, Executes step u (finish m hit) z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨actual, member, ad, run, task, pre, op, write, ad₂, run₂, task₂, allRun, allAd, cost, price⟩ :=
    Seeker.Operational106.namedService C hc hr side hit m
  exact ⟨classifiedProfiles C (cut m), actual, member, ad, run, task, pre, op, write, ad₂, run₂, task₂, allRun,
    allAd, cost, price, Seeker.Operational106.future C hc hr side hit m u⟩

end Seeker.Operational106
