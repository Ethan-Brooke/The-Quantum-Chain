import R467Marks
import R467Residual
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
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
namespace Seeker.RowBridge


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

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

def flatPlace : Place Room Unit where
  out := listed.out
  step _ s := ((s.1.1,passage flat s.1.2),s.2)

theorem flatPlaceSteps : OccupantSteps flatPlace ∧ flatPlace.CanRest :=
  ⟨occupantSteps_of_rest_or_reentry _ (fun _ => Or.inl (fun _ => rfl)),(),fun _ => rfl⟩

theorem flatBlock (s : Room) :
    Executes stepQO three (put flat s) (put flat (flatPlace.step () s)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

/-- The two native three-tick models both meet the row's uniform rule and both can rest.
The original charged histories answer differently across those two backgrounds. -/
theorem comparison (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 ∧
    OccupantSteps listed ∧ listed.CanRest ∧ OccupantSteps flatPlace ∧ flatPlace.CanRest ∧
    listed.recordProfile (released false m) = listed.recordProfile (released true m) ∧
    (∀ a, Executes stepQO Coupling.trial (loadAt flat relayLink a m) (endpoint m a) ∧
      met C hr hq (endpoint m a) ∧
      (InClassQO C gTwo (endpoint m a) sameWord.val ↔ a = false) ∧
      (InClassQO C gTwo (loadAt flat relayLink a m) ⟨gTwo,twice⟩ ↔ a = false)) ∧
    met C hr hq (put relayLink (nextRoom (released false m))) ∧
    (∀ a, Executes stepQO Coupling.trial (loadAt flat flat a m) (put flat (flatFinish m)) ∧
       met C hr hq (put flat (flatFinish m)) ∧ InClassQO C gTwo (loadAt flat flat a m) ⟨gTwo,twice⟩ ∧
       ∃ y, Executes stepQO Coupling.trial (put flat (flatFinish m)) y ∧ met C hr hq y) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨original,linked,cost1,cost2,bill,first,_,_,_,_,again,_⟩ := afterTwoSuccesses C hc m
  refine ⟨original,linked,cost1,cost2,bill,listedSteps,listedCanRest,flatPlaceSteps.1,
    flatPlaceSteps.2,sameRecords C hc m,?_,again,?_⟩
  · intro a
    obtain ⟨run,_,done,_,_,_,guard,both⟩ := first a
    exact ⟨run,done,guard,both⟩
  · intro a
    obtain ⟨go,_,_,ok,_⟩ := flatService C hc hr a m
    exact ⟨go,resultTransfer C hr hq (put flat (flatFinish m)) ok,flatContinues C hc hr hq a m⟩

end Seeker.RowBridge
