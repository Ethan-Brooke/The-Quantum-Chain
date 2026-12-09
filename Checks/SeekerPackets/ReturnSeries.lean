import ReturnGuard
import ReturnHistory
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
namespace Seeker.Return


open LawsOfForm (Expr)

def series (e : Expr) := (writeServe site).append (gated e)
def enabled (C : NNReal) (m : Memory) (flip : Bool) (e : Expr) :=
  InClass C gTwo (FirstPairRecord.start site flip m) ⟨gTwo,series e⟩

theorem seriesPrice (e : Expr) :
    charge (series e) = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge (series e)) = 3 := by
  have head : charge (writeServe site) = resource gTwo (pKeepTwo site).val := bill_at_every_phase 0 site
  have eq : charge (series e) = resource gTwo (pKeepTwo site).val := by
    rw [series,charge_append,head,gateBill,bill,Finset.union_self]
  exact ⟨eq, (congrArg (calibration gTwo) eq).trans (ServingMotion.exact_bill site)⟩

theorem connect (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip : Bool) (e : Expr) :
    enabled C m flip e ↔ admits C (named m) e := by
  obtain ⟨first,_,_⟩ := initialService C hc hr m flip
  have ok := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  constructor
  · rintro ⟨⟨y,go⟩,_⟩
    obtain ⟨x,left,right⟩ := (executes_append step (writeServe site) (gated e) _ _).mp go
    have same := endpoint _ left first
    subst x
    refine ⟨⟨_,right⟩,?_⟩
    change calibration gTwo (charge (gated e)) ≤ _
    rw [gateBill,bill]
    exact ok
  · rintro ⟨⟨y,go⟩,_⟩
    refine ⟨⟨_,(executes_append step (writeServe site) (gated e) _ _).mpr ⟨_,first,go⟩⟩,?_⟩
    change calibration gTwo (charge (series e)) ≤ _
    rw [(seriesPrice e).1]
    exact ok

theorem commonDecision (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip : Bool) :
    enabled C m flip agreeWire ↔ LawsOfForm.value (m.2 0) = LawsOfForm.value (m.2 9) := by
  rw [connect C hc hr]
  exact (threeTests C hc hr (named m) (namedLive m)).2.2

theorem gateRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (h : Live s) (e : Expr) (yes : admits C s e) :
    Executes step (gated e) s (renew (atGate s e)) ∧
    cls C (renew (atGate s e)) = cls C (ServingMotion.finish (settled s)) ∧
    satisfies C hr (renew (atGate s e)) ∧
    (renew (atGate s e)).1.1 = s.1.1 := by
  obtain ⟨sweep,_,grid,_,_⟩ := pairRun order s
  have paid : (settled s).1.1 (pairKey site) = true := by
    unfold settled
    rw [grid]
    exact h.1
  obtain ⟨back,checkedRun,_,_⟩ := ReadAfterService.reads_after_full_service C hc site e (settled s) paid
  have passTest := checkedRun.mpr ((exactGate C hc hr s h e).mp yes)
  have ready := gateLive s h e
  have next := cycleServes C hc hr _ ready
  refine ⟨?_,(sameClassAgain C _ ready).trans back,next.2.2.2.1,(unchangedBook (atGate s e)).trans (congrArg Prod.fst (gateData s e).1)⟩
  exact (executes_append step (pass order) ((probeAt e).append run) _ _).mpr
    ⟨_,sweep,(executes_append step (probeAt e) run _ _).mpr ⟨_,passTest,next.2.1⟩⟩

theorem throughBoth (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip : Bool) (yes : LawsOfForm.value (m.2 0) = LawsOfForm.value (m.2 9)) :
    let old := named m
    let next := renew (atGate old agreeWire)
    Executes step (series agreeWire) (FirstPairRecord.start site flip m) next ∧
    satisfies C hr old ∧ satisfies C hr next ∧ next.1.1 = old.1.1 ∧
    cls C next = cls C (ServingMotion.finish (settled old)) ∧
    charge (series agreeWire) = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge (series agreeWire)) = 3 := by
  obtain ⟨first,task,_⟩ := initialService C hc hr m flip
  have ok := (connect C hc hr m flip agreeWire).mp ((commonDecision C hc hr m flip).mpr yes)
  obtain ⟨second,back,all,book⟩ := gateRun C hc hr (named m) (namedLive m) _ ok
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,first,second⟩,task,all,book,back,seriesPrice _⟩

end Seeker.Return
