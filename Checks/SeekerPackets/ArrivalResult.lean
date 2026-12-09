import ArrivalService
import ArrivalRepeat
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

theorem freshFork (C : NNReal) (hc : 1 ≤ C) (m : Memory) (a : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let x := loadAt flat relayLink a m
    let t := put relayLink (freshCut a m)
    let y := endpoint m a
    let z := put relayLink (lateFinish a m)
    FirstHome (Coupling.source a) (freshCut a m).1.2 6 ∧
    Executes stepQO motion x t ∧
    Executes stepQO (writeServe site) t y ∧
    InClassQO C gTwo t ⟨gTwo,writeServe site⟩ ∧
    Executes stepQO Coupling.trial t z ∧ InClassQO C gTwo t sameWord.val ∧
    Executes stepQO Coupling.trial x y ∧ InClassQO C gTwo x sameWord.val ∧
    Executes stepQO (motion.append Coupling.trial) x z ∧ InClassQO C gTwo x laterWord.val ∧
    met C hr hq y ∧ met C hr hq z ∧ memoryEq y z ∧
    (InClassQO C gTwo y sameWord.val ↔ a = false) ∧ InClassQO C gTwo z sameWord.val ∧
    (∃ u, Executes stepQO ((motion.append Coupling.trial).append Coupling.trial) x u ∧
      met C hr hq u) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨go,paid,_,done⟩ := works C hc hr hq _ (firstLive a m)
  obtain ⟨flight,run,ad,_,extended,bill,ok⟩ :=
    beforeAndAfter C hc hr hq (start site a m) (freshLive a m)
  obtain ⟨u,h,r⟩ := (executes_append stepQO motion (writeServe site) _ _).mp go
  have eq := uniqueQ _ h flight
  subst u
  obtain ⟨again,inClass,_,result⟩ := works C hc hr hq _ (canRepeat a m)
  exact ⟨(bothArrivals a m).1,flight,r,(immediate C hc _).mpr (firstLive a m),
    run,ad,go,paid,extended,bill,done,ok,(oldBook a m).2.2.2,secondAdmission C hc a m,inClass,
    _,(executes_append stepQO _ _ _ _).mpr ⟨_,extended,again⟩,result⟩

theorem timingObservable (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let y := endpoint m true
    let z := put relayLink (lateFinish true m)
    memoryEq y z ∧ APFB01.physicalClass (InClassQO C gTwo) y ≠
      APFB01.physicalClass (InClassQO C gTwo) z := by
  intro y z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,eq,no,yes,_⟩ := freshFork C hc m true
  let read : APFB01.PhysicalState (InClassQO C gTwo) → Prop := Quot.lift
    (fun x => InClassQO C gTwo x sameWord.val) (fun _ _ e => congrFun e _)
  refine ⟨eq,?_⟩
  intro h
  have a : read (APFB01.physicalClass (InClassQO C gTwo) z) := yes
  rw [← h] at a
  exact Bool.noConfusion (no.mp a)

theorem bothContinuous (a : Bool) (m : Memory) :
    (let twiceLocal := fun F => cycle3 relayLink (cycle3 relayLink F)
     (twiceLocal (Coupling.source a) = (freshCut a m).1.2 ∧
      twiceLocal (freshCut a m).1.2 = (cutQ relayLink (freshCut a m)).1.2) ∧
     (twiceLocal (released a m).1.2 = (arrived a m).1.2 ∧
      twiceLocal (arrived a m).1.2 = (cutQ relayLink (arrived a m)).1.2)) := by
  have u : layer 0 (released a m).1.2 := by
    rw [heldField]
    exact startLayer _
  exact ⟨continuous (start site a m) (startLayer (FirstPairRecord.rawJoint a)),
    continuous (released a m) u⟩

end Seeker.Arrival
