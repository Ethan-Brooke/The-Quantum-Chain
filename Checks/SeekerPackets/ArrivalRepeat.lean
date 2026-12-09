import ArrivalExecution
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
open Seeker.FieldNetwork
namespace Seeker.Arrival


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
set_option maxHeartbeats 20000000

theorem fromSameFinish (C : NNReal) (hc : 1 ≤ C) (m : Memory) (a : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let t := put relayLink (arrived a m)
    let z := put relayLink (nextRoom (arrived a m))
    Executes stepQO Coupling.trial (loadAt flat relayLink a m) (endpoint m a) ∧
    met C hr hq (endpoint m a) ∧
    FirstHome (released a m).1.2 (arrived a m).1.2 6 ∧
    Executes stepQO motion (endpoint m a) t ∧
    (InClassQO C gTwo t ⟨gTwo,writeServe site⟩ ↔ a = false) ∧
    (InClassQO C gTwo (endpoint m a) sameWord.val ↔ a = false) ∧
    Executes stepQO Coupling.trial t z ∧ InClassQO C gTwo t sameWord.val ∧
    InClassQO C gTwo (endpoint m a) laterWord.val ∧
    Executes stepQO (Coupling.trial.append (motion.append Coupling.trial))
      (loadAt flat relayLink a m) z ∧
    InClassQO C gTwo (loadAt flat relayLink a m)
      ⟨gTwo,Coupling.trial.append (motion.append Coupling.trial)⟩ ∧
    met C hr hq z := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨go,_,_,done⟩ := works C hc hr hq _ (firstLive a m)
  obtain ⟨flight,run,ad,_,extended,paid,ok⟩ :=
    beforeAndAfter C hc hr hq (released a m) (stillLive a m)
  have all := (executes_append stepQO Coupling.trial (motion.append Coupling.trial) _ _).mpr
    ⟨_,go,extended⟩
  refine ⟨go,done,(bothArrivals a m).2,flight,
    (immediate C hc _).trans (secondLive a m),secondAdmission C hc a m,run,ad,paid,all,
    ⟨⟨_,all⟩,?_⟩,ok⟩
  change calibration gTwo (charge (Coupling.trial.append (motion.append Coupling.trial))) ≤ _
  rw [repeatBill.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem noPriority (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let s := put relayLink (arrived false m)
    ¬ ∀ w : Word Fr gTwo gTwo, InClassQO C gTwo s ⟨gTwo,w⟩ →
      charge w = keys → (∃ y, Executes stepQO w s y ∧ met C hr hq y) →
      ∃ tail, w = Word.cons (writer site) tail := by
  intro hr hq s law
  obtain ⟨_,_,_,_,_,_,run,paid,_,_,_,done⟩ := fromSameFinish C hc m false
  obtain ⟨v,e⟩ := law Coupling.trial paid Coupling.cost.2.1 ⟨_,run,done⟩
  cases e

end Seeker.Arrival
