import FieldSwitch
import FieldWitness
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
namespace Seeker.FieldGate


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

def prior (m : Memory) := Control.result (named m)
def chain (b : Bool) := Control.path.append (path b)

theorem priced :
    charge (chain false) ∪ charge (chain true) = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge (chain false) ∪ charge (chain true)) = 3 := by
  have e : charge (writeServe site) = resource gTwo (pKeepTwo site).val :=
    bill_at_every_phase 0 site
  have p (b : Bool) : charge (chain b) = resource gTwo (pKeepTwo site).val := by
    rw [chain,Control.path,charge_append,charge_append,e,Control.billing.2,price,
      Finset.union_self,Finset.union_self]
  rw [p,p,Finset.union_self]
  exact ⟨rfl,ServingMotion.exact_bill site⟩

theorem carried (m : Memory) :
    selected (prior m) = (value (m.2 0) ^^ value (m.2 9)) := by
  rw [choice]
  exact (Control.drives (named m)).2.2.2

theorem chainIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip b : Bool) (z : St gTwo) :
    Executes step (chain b) (FirstPairRecord.start site flip m) z ↔
      b = selected (prior m) ∧ z = finish (prior m) := by
  have old := (Control.fromProduct C hc hr m flip).1
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  rw [choice,chain,executes_append]
  constructor
  · rintro ⟨u,h,t⟩
    have e : u = prior m := endpoint _ h old
    subst u
    rw [exactSyntax] at t
    obtain ⟨_,⟨_,rfl⟩,go⟩ := t
    exact noGuess C hc hr _ live b z go
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,old,(actual C hc hr _ live).2.2.2.2.2⟩

theorem history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip : Bool) :
    let s := prior m
    let start := FirstPairRecord.start site flip m
    Executes step (chain (selected s)) start (finish s) ∧
    InClass C gTwo start ⟨gTwo,chain (selected s)⟩ ∧
    (probe C (cut s) ↔ value (m.2 0) ≠ value (m.2 9)) ∧
    satisfies C hr (named m) ∧ satisfies C hr s ∧
    satisfies C hr (renew (reset s)) ∧ satisfies C hr (finish s) ∧
    (finish s).1.1 = (named m).1.1 ∧ cls C (finish s) = cls C s ∧
    Executes step run (renew (reset s)) (finish s) ∧
    charge (chain (selected s)) = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge (chain (selected s))) = 3 := by
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  obtain ⟨_,_,a,b,book,_,e,_⟩ := Control.fromProduct C hc hr m flip
  obtain ⟨_,c,d,book2,eq,_⟩ := whole C hc hr _ live
  have go := (chainIff C hc hr m flip (selected (prior m)) (finish (prior m))).mpr ⟨rfl,rfl⟩
  have cost (i : Bool) : charge (chain i) = resource gTwo (pKeepTwo site).val := by
    rw [chain,charge_append,e,price,Finset.union_self]
  refine ⟨go,⟨⟨_,go⟩,?_⟩,?_,a,b,c,d,book2.trans book,eq,
    (actual C hc hr _ live).2.2.2.2.1,cost _,?_⟩
  · change calibration gTwo (charge (chain _)) ≤ _
    rw [cost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [observed C hc _ live,← choice,carried]
    cases value (m.2 0) <;> cases value (m.2 9) <;> decide
  · rw [cost]; exact ServingMotion.exact_bill site

end Seeker.FieldGate
