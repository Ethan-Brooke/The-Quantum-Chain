import DispatchOrbit
import FieldPolicy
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


def paired (s : Room) : Room := (s.1,(z s).2)
def saved (s : Room) := ServingMotion.finish (paired s)
def arrived (s : Room) := renew (saved s)
def finalStateOf (s : Room) := renew (arrived s)
def tail := Control.keeper.append (JointTicks.run.append run)

theorem preserved (s : Room) (live : Live s) (r : held (R s)) (C : NNReal) :
    Live (saved s) ∧ cls C (saved s) = cls C s ∧
    ∀ i : ServiceMemory.Inside, value ((z s).2.2 i) = value (s.2.2 i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,l,h⟩ := sequenceOf s r
  have a := Control.allInside _ _ l h
  refine ⟨⟨live.1,⟨_,rfl⟩,live.2.2⟩,?_,a⟩
  obtain ⟨x,e⟩ := live.2.1
  subst s
  apply (ServiceMemory.same_after_service_iff C (paired (ServingMotion.finish x)) x rfl).mpr
  intro i
  exact (a i).trans (congrArg value (ServiceMemory.inside_through_service x i))

theorem returnToService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (live : Live s) (r : held (R s)) :
    Executes step tail (z s) (finalStateOf s) ∧
    Executes step JointTicks.run (merge (saved s)) (arrived s) ∧
    Executes step run (arrived s) (finalStateOf s) ∧
    satisfies C hr (arrived s) ∧ satisfies C hr (finalStateOf s) ∧
    cls C (finalStateOf s) = cls C s ∧ (finalStateOf s).1.1 = s.1.1 ∧ Live (finalStateOf s) := by
  obtain ⟨a,eq,_⟩ := preserved s live r C
  have b := survives _ a
  have j := converge C hc hr _ a
  have m := cycleServes C hc hr _ b
  have e : ServingMotion.finish (z s) = merge (saved s) := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact (gridCycle s r).2.2
    · exact (gridCycle s r).2.1
  have k : Executes step Control.keeper (z s) (merge (saved s)) :=
    (ServingMotion.executes_iff site (z s) _).mpr ⟨live.1,e.symm⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,k,(executes_append step _ _ _ _).mpr
    ⟨_,j,m.2.1⟩⟩,j,m.2.1,(cycleServes C hc hr _ a).2.2.2.1,m.2.2.2.1,
    (sameClassAgain C _ b).trans ((sameClassAgain C _ a).trans eq),rfl,survives _ b⟩

end Seeker.Dispatch
