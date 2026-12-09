import OrderOrbit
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
open Seeker.Dispatch
namespace Seeker.Order


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

def anchor (s : Room) : Room := (s.1,(four s).2)
def keeperState (s : Room) := ServingMotion.finish (anchor s)
def meet (s : Room) := renew (keeperState s)
def out (s : Room) := renew (meet s)
def historyWord (s : Room) (b : Bool) := (part s b).append ((part (twice s) (!b)).append tail)

theorem rawBook (s : Room) : (four s).1 = s.1 := by
  have eq (x : Room) : (hand x).1 = x.1 := rfl
  simp only [four,twice,eq]

theorem fixedMemory (s t : Room) (live : Live s)
    (inside : ∀ i : ServiceMemory.Inside, value (t.2.2 i) = value (s.2.2 i)) (C : NNReal) :
    Live (ServingMotion.finish (s.1,t.2)) ∧
    cls C (ServingMotion.finish (s.1,t.2)) = cls C s := by
  refine ⟨⟨live.1,⟨_,rfl⟩,live.2.2⟩,?_⟩
  obtain ⟨x,e⟩ := live.2.1
  subst s
  apply (ServiceMemory.same_after_service_iff C (x.1,t.2) x rfl).mpr
  intro i
  exact (inside i).trans (congrArg value (ServiceMemory.inside_through_service x i))

theorem available (s : Room) (live : Live s) (r : held (R s)) (C : NNReal) :
    Live (keeperState s) ∧ cls C (keeperState s) = cls C s :=
  fixedMemory s (four s) live (restoredAll s r).2.2.2 C

theorem backEq (s t : Room) (h : t.1 = s.1) :
    shiftGrid t (earlier s.1.2) = merge (s.1,t.2) := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change t.1.1 = s.1.1
  rw [h]

theorem suffixRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (live : Live s) (r : held (R s)) :
    Executes step tail (restored s) (out s) ∧
    Executes step JointTicks.run (merge (keeperState s)) (meet s) ∧
    Executes step run (meet s) (out s) ∧
    satisfies C hr (meet s) ∧ satisfies C hr (out s) ∧
    cls C (out s) = cls C s ∧ (out s).1.1 = s.1.1 ∧ Live (out s) := by
  obtain ⟨a,eq⟩ := available s live r C
  have b := survives _ a
  have j := converge C hc hr _ a
  have m := cycleServes C hc hr _ b
  have back : restored s = merge (anchor s) := backEq s (four s) (rawBook s)
  have k : Executes step Control.keeper (restored s) (merge (keeperState s)) := by
    rw [back]
    exact (ServingMotion.executes_iff site (merge (anchor s)) _).mpr ⟨live.1,rfl⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k,(executes_append step _ _ _ _).mpr
    ⟨_,j,m.2.1⟩⟩,j,m.2.1,(cycleServes C hc hr _ a).2.2.2.1,m.2.2.2.1,
    (sameClassAgain C _ b).trans ((sameClassAgain C _ a).trans eq),rfl,survives _ b⟩

theorem sameKeys (s : Room) (b : Bool) : charge (historyWord s b) = keys := by
  have j : charge JointTicks.run = keys := JointTicks.resource_identical
  have k : charge run = keys := bill
  have e : charge Control.keeper = keys := rfl
  have tt : charge tail = keys := by
    rw [tail,charge_append,charge_append,e,j,k,Finset.union_self,Finset.union_self]
  rw [historyWord,charge_append,charge_append,tt,Finset.union_eq_right.mpr (partCost _ _),
    Finset.union_eq_right.mpr (partCost _ _)]

end Seeker.Order
