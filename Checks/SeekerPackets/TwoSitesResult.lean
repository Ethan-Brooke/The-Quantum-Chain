import TwoSitesArrival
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
open Seeker.RowBridge
namespace Seeker.FieldNetwork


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

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem sameB06 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 ∧
    charge three = ∅ ∧
    (∀ a, Executes stepQO Coupling.trial (loadAt flat relayLink a m) (endpoint m a) ∧
      met C hr hq (endpoint m a) ∧
      FirstHome (Coupling.source a) (twiceQ relayLink (Coupling.source a)) 6 ∧
      FirstHome (released a m).1.2 (twiceQ relayLink (released a m).1.2) 6 ∧
      Executes stepQO three (endpoint m a) (put relayLink (advance (released a m))) ∧
      Executes stepQO three (put relayLink (advance (released a m)))
        (put relayLink (advance (advance (released a m)))) ∧
      ports (advance (released a m)) = exchange (ports (released a m)) ∧
      ports (advance (advance (released a m))) = exchange (ports (advance (released a m))) ∧
      (InClassQO C gTwo (endpoint m a) sameWord.val ↔
        (exchange (exchange (ports (released a m)))).1.1 = true) ∧
      (InClassQO C gTwo (endpoint m a) sameWord.val ↔ a = false)) ∧
    Executes stepQO twice (loadAt flat relayLink false m)
      (put relayLink (nextRoom (released false m))) ∧
    met C hr hq (put relayLink (nextRoom (released false m))) := by
  obtain ⟨orig,linked,k,b,c,first,_,_,_,go,ok,_⟩ := afterTwoSuccesses C hc m
  refine ⟨orig,linked,k,b,c,advanceFree,?_,go,ok⟩
  intro a
  obtain ⟨run,_,done,_⟩ := first a
  obtain ⟨x,y⟩ := bothArrivals a m
  refine ⟨run,done,x,y,advanceRuns _,advanceRuns _,(flow m a).1,(flow m a).2,?_,
    secondAdmission C hc a m⟩
  exact (secondAdmission C hc a m).trans
    ((guardTrace a m).2.2.symm.trans (projection _ (inFamily a m)).2.2.symm)

end Seeker.FieldNetwork
