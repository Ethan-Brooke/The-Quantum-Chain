import DispatchDuo
import DispatchStop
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
open Seeker.FieldGate
namespace Seeker.Dispatch


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


def word (s : Room) (b : Bool) := (prefixOf s b).append tail
def complete (m : Memory) (b : Bool) := Control.path.append (word (prior m) b)

theorem billOf (s : Room) (b : Bool) : charge (word s b) = keys := by
  have j : charge JointTicks.run = keys := JointTicks.resource_identical
  have k : charge run = keys := bill
  have e : charge Control.keeper = keys := rfl
  rw [word,tail,charge_append,charge_append,charge_append,j,k,e,Finset.union_self,
    Finset.union_self,Finset.union_eq_right.mpr (prefixCost _ _)]

theorem identicalFinish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (live : Live s) (r : held (R s)) (b : Bool) :
    Executes step (before s b) s (midway s b) ∧
    (probe C (midway s b) ↔ b = true) ∧
    Executes step (later s b) (midway s b) (z s) ∧
    Executes step (word s b) s (finalStateOf s) ∧
    InClass C gTwo s ⟨gTwo,word s b⟩ ∧
    satisfies C hr (arrived s) ∧ satisfies C hr (finalStateOf s) ∧
    cls C (finalStateOf s) = cls C s ∧ calibration gTwo (charge (word s b)) = 3 := by
  obtain ⟨go,_,_,ta,tb,cl,_⟩ := returnToService C hc hr s live r
  have a := beginBoth s b
  have d := endBoth s b r
  have ok : Executes step (word s b) s (finalStateOf s) :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr ⟨_,a,d⟩,go⟩
  refine ⟨a,(probeIff C hc _).trans (writerAtSix b s live),d,ok,
    ⟨⟨_,ok⟩,?_⟩,ta,tb,cl,?_⟩
  · change calibration gTwo (charge (word s b)) ≤ _
    rw [billOf]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [billOf]; exact ServingMotion.exact_bill site

theorem completeBoth (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip b : Bool) :
    let s := prior m
    let start := FirstPairRecord.start site flip m
    Executes step (complete m b) start (finalStateOf s) ∧
    InClass C gTwo start ⟨gTwo,complete m b⟩ ∧
    (probe C (midway s b) ↔ b = true) ∧
    satisfies C hr (named m) ∧ satisfies C hr s ∧
    satisfies C hr (arrived s) ∧ satisfies C hr (finalStateOf s) ∧
    Executes step run (arrived s) (finalStateOf s) ∧
    (finalStateOf s).1.1 = (named m).1.1 ∧
    charge (complete m b) = keys ∧ calibration gTwo (charge (complete m b)) = 3 := by
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  have r : held (R (prior m)) := (Control.drives _).2.1
  obtain ⟨pre,_,x,y,book,_,price,_⟩ := Control.fromProduct C hc hr m flip
  obtain ⟨_,test,_,post,_,a,d,_⟩ := identicalFinish C hc hr _ live r b
  obtain ⟨_,_,original,_,_,_,e,_⟩ := returnToService C hc hr _ live r
  have go : Executes step (complete m b) (FirstPairRecord.start site flip m) (finalStateOf (prior m)) :=
    (executes_append step _ _ _ _).mpr ⟨_,pre,post⟩
  have k : charge (complete m b) = keys := by
    change charge Control.path = keys at price
    rw [complete,charge_append,price,billOf,Finset.union_self]
  refine ⟨go,⟨⟨_,go⟩,?_⟩,test,x,y,a,d,original,e.trans book,k,?_⟩
  · change calibration gTwo (charge (complete m b)) ≤ _
    rw [k]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [k]; exact ServingMotion.exact_bill site

end Seeker.Dispatch
