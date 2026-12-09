import FieldLatch
import FieldRoute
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

def beginAt (b : Bool) := (arm b).append (front b)
def resumeAt (b : Bool) := (back b).append (JointTicks.run.append run)
def path (b : Bool) := (beginAt b).append (resumeAt b)
def cut (s : St gTwo) := point (signal s) (reset s)
def finish (s : St gTwo) := renew (renew (reset s))
def accepted (C : NNReal) (s : St gTwo) (b : Bool) :=
  InClass C gTwo s ⟨gTwo,path b⟩

theorem beginIff (b : Bool) (s t : St gTwo) (live : Live s) :
    Executes step (beginAt b) s t ↔ b = signal s ∧ t = cut s := by
  rw [beginAt,executes_append]
  constructor
  · rintro ⟨x,go,f⟩
    obtain ⟨rfl,rfl⟩ := (armed s x live b).mp go
    exact ⟨rfl,endpoint _ f (sixExec _ _)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(armed s _ live _).mpr ⟨rfl,rfl⟩,sixExec _ _⟩

theorem price (b : Bool) : charge (path b) = resource gTwo (pKeepTwo site).val := by
  have j : charge JointTicks.run = resource gTwo (pKeepTwo site).val := JointTicks.resource_identical
  have k : charge run = resource gTwo (pKeepTwo site).val := bill
  rw [path,beginAt,resumeAt,charge_append,charge_append,charge_append,charge_append,
    armBill,(tickPrice b).1,(tickPrice b).2,j,k,Finset.union_empty,Finset.union_self,
    Finset.empty_union,Finset.union_self]

theorem totalBill :
    charge (path false) ∪ charge (path true) = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge (path false) ∪ charge (path true)) = 3 := by
  rw [price,price,Finset.union_self]
  exact ⟨rfl,ServingMotion.exact_bill site⟩

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    Executes step (beginAt (signal s)) s (cut s) ∧
    (runs (writer site) (cut s) ↔ signal s = true) ∧
    Executes step (back (signal s)) (cut s) (merge (reset s)) ∧
    Executes step JointTicks.run (merge (reset s)) (renew (reset s)) ∧
    Executes step run (renew (reset s)) (finish s) ∧
    Executes step (path (signal s)) s (finish s) := by
  have a := (equipped s live).1
  have x := (beginIff _ s _ live).mpr ⟨rfl,rfl⟩
  have y := rejoin (signal s) (reset s)
  have z := converge C hc hr _ a
  have v := (cycleServes C hc hr _ (survives _ a)).2.1
  exact ⟨x,(midTest _ _ a).1,y,z,v,(executes_append step _ _ _ _).mpr
    ⟨_,x,(executes_append step _ _ _ _).mpr
      ⟨_,y,(executes_append step _ _ _ _).mpr ⟨_,z,v⟩⟩⟩⟩

theorem admittedIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) (b : Bool) :
    accepted C s b ↔ b = signal s := by
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    obtain ⟨mid,head,_⟩ := (executes_append step (beginAt b) (resumeAt b) s z).mp go
    exact ((beginIff b _ _ live).mp head).1
  · rintro rfl
    refine ⟨⟨_,(actual C hc hr s live).2.2.2.2.2⟩,?_⟩
    change calibration gTwo (charge (path _)) ≤ _
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem whole (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    (∃! b, accepted C s b) ∧ satisfies C hr (renew (reset s)) ∧
    satisfies C hr (finish s) ∧ (finish s).1.1 = s.1.1 ∧ cls C (finish s) = cls C s ∧
    Live (finish s) ∧ protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) := by
  obtain ⟨a,_,_,eq⟩ := equipped s live
  have b := survives _ a
  refine ⟨⟨_,(admittedIff C hc hr s live _).mpr rfl,
    fun i ok => (admittedIff C hc hr s live i).mp ok⟩,
    (cycleServes C hc hr _ a).2.2.2.1,(cycleServes C hc hr _ b).2.2.2.1,rfl,
    (sameClassAgain C _ b).trans ((sameClassAgain C _ a).trans (eq C)),survives _ b,
    (wholeTask C hr).2,(wholeTask C hr).1⟩

end Seeker.FieldGate
