import ControlService
import ReturnSeries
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
open Seeker.Return
namespace Seeker.Control


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

theorem heldStep (s : St gTwo) (r : held (R s)) :
    L (done s) = L s ∧ held (R (done s)) ∧
    rightD (done s) = if (L s).1 then J (rightD s) else rightD s := by
  obtain ⟨ok,_,turn⟩ := signedAction s r
  refine ⟨(retain s).1.trans (onRings s).1,?_,?_⟩
  · rw [(retain s).2]; exact ok
  · change readD (R (done s)) = _
    rw [(retain s).2]
    exact turn

theorem rotated (x : D) : pole (J x) = !pole x := by
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> rfl

theorem drives (s : St gTwo) :
    held (L (result s)) ∧ held (R (result s)) ∧ (L (result s)).1 = (L s).1 ∧
    (R (result s)).1 = ((L s).1 ^^ (R s).1) := by
  obtain ⟨l,r,a,b⟩ := bothSettled s
  obtain ⟨fixed,ok,turn⟩ := heldStep (settled s) r
  unfold result
  rw [fixed]
  refine ⟨l,ok,a,?_⟩
  have e : pole (rightD (settled s)) = (R s).1 := (Contact.sideBit _ r).trans b
  rw [← Contact.sideBit _ ok]
  change pole (rightD (done (settled s))) = _
  rw [turn,a]
  cases (L s).1
  · simpa using e
  · simp only [if_true,rotated,e]
    cases (R s).1 <;> rfl

theorem laterTest (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    (answers C (result s) leftWire ↔ (L s).1 = true) ∧
    (answers C (result s) rightWire ↔ (L s).1 ≠ (R s).1) := by
  have alive := (service C hc hr s live).2.2.2.1
  obtain ⟨a,b,_⟩ := paidTests C hc _ alive.1
  obtain ⟨l,r,x,y⟩ := drives s
  have u : pole (leftD (result s)) = (L s).1 := (Contact.sideBit _ l).trans x
  have v : pole (rightD (result s)) = ((L s).1 ^^ (R s).1) := (Contact.sideBit _ r).trans y
  rw [a,b,u,v]
  cases (L s).1 <;> cases (R s).1 <;> decide

def path := (writeServe site).append forward

theorem fromProduct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (flip : Bool) :
    let old := named m
    let next := result old
    Executes step path (FirstPairRecord.start site flip m) next ∧
    InClass C gTwo (FirstPairRecord.start site flip m) ⟨gTwo,path⟩ ∧
    satisfies C hr old ∧ satisfies C hr next ∧ next.1.1 = old.1.1 ∧
    (answers C next rightWire ↔ value (m.2 0) ≠ value (m.2 9)) ∧
    charge path = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge path) = 3 := by
  obtain ⟨first,task,price⟩ := initialService C hc hr m flip
  obtain ⟨go,_,_,_,all,grid,_⟩ := service C hc hr (named m) (namedLive m)
  have full : Executes step path (FirstPairRecord.start site flip m) (result (named m)) :=
    (executes_append step _ _ _ _).mpr ⟨_,first,go⟩
  have cost : charge path = resource gTwo (pKeepTwo site).val := by
    rw [path,charge_append,price,bill,billing.2,Finset.union_self]
  refine ⟨full,⟨⟨_,full⟩,?_⟩,task,all,(congrArg Prod.fst grid).trans (unchangedBook _),
    (laterTest C hc hr _ (namedLive m)).2,cost,?_⟩
  · change calibration gTwo (charge path) ≤ _
    rw [cost]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [cost]; exact ServingMotion.exact_bill site

theorem contrast (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    R (past true false) = R (past false false) ∧
    (result (past true false)).1 = (result (past false false)).1 ∧
    answers C (result (past true false)) rightWire ∧
    ¬ answers C (result (past false false)) rightWire := by
  have ex (i : Bool) := (service C hc hr (past i false) (namedLive _)).1
  have t (i : Bool) := (laterTest C hc hr (past i false) (namedLive _)).2
  refine ⟨?_,ResponseDependence.same_grid_after_response forward
    (x := past true false) (y := past false false) rfl (ex true) (ex false),
    (t true).mpr ?_,fun h => (t false).mp h rfl⟩
  · apply Prod.ext
    · rfl
    · funext j; fin_cases j <;> rfl
  · rw [(inputs true false).1,(inputs true false).2.1]; decide

end Seeker.Control
