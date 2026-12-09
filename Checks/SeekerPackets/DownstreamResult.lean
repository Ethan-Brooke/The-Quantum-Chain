import DownstreamUse
import DownstreamFlat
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
namespace Seeker.Downstream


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

/-- A fixed background and fixed word. Two successful services with identical
books and marks, followed by different admission of the very same word. -/
theorem afterTwoSuccesses (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 ∧
    (∀ a, Executes stepQO trial (loadAt flat relayLink a m) (endpoint m a) ∧
      InClassQO C gTwo (loadAt flat relayLink a m) sameWord.val ∧
      met C hr hq (endpoint m a) ∧
      (endpoint m a).1.1.1 (pairKey site) = true ∧
      Executes stepQO motion (endpoint m a) (put relayLink (cutQ relayLink (released a m))) ∧
      (runsQO (writer site) (put relayLink (cutQ relayLink (released a m))) ↔ a = false) ∧
      (InClassQO C gTwo (endpoint m a) sameWord.val ↔ a = false) ∧
      (InClassQO C gTwo (loadAt flat relayLink a m) ⟨gTwo,twice⟩ ↔ a = false)) ∧
    memoryEq (endpoint m false) (endpoint m true) ∧
    APFB01.physicalClass (InClassQO C gTwo) (endpoint m false) ≠
      APFB01.physicalClass (InClassQO C gTwo) (endpoint m true) ∧
    OddLoop relayLink ∧
    Executes stepQO twice (loadAt flat relayLink false m)
      (put relayLink (nextRoom (released false m))) ∧
    met C hr hq (put relayLink (nextRoom (released false m))) ∧
    ∀ a, InClassQO C gTwo (loadAt flat flat a m) ⟨gTwo,twice⟩ := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have orig := (exactTask C hr).1
  obtain ⟨again,_,_,ok⟩ := works C hc hr hq (released false m) ((secondLive false m).mpr rfl)
  refine ⟨orig,(transportJoint C hr hq _ sameWord).mpr orig,cost.2.1,priceTwice.1,priceTwice.2,
    ?_,carriedForward C hc m,separated C hc m,loopFromUse C hc m,
    (executes_append stepQO trial trial _ _).mpr ⟨_,reaches C hc false m,again⟩,ok,
    fun a => (flatContinues C hc hr hq a m).1⟩
  intro a
  obtain ⟨go,admit,_,done⟩ := works C hc hr hq _ (firstLive a m)
  exact ⟨go,admit,done,(afterWriter (start site a m)).2,motionRun relayLink (released a m),
    secondLive a m,secondAdmission C hc a m,singleBill C hc a m⟩

end Seeker.Downstream
