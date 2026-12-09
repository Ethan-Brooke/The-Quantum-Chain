import ArrivalNumbers
import ArrivalWord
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

theorem beforeAndAfter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (ok : Downstream.signal (cutQ relayLink s) ≠ zeroJ) :
    let t := cutQ relayLink s
    let z := put relayLink (nextRoom t)
    Executes stepQO motion (put relayLink s) (put relayLink t) ∧
    Executes stepQO Coupling.trial (put relayLink t) z ∧
    InClassQO C gTwo (put relayLink t) sameWord.val ∧
    WriterBoundary.ServesAt C hr (cutQ relayLink t) (act (writer site) (cutQ relayLink t)) ∧
    Executes stepQO (motion.append Coupling.trial) (put relayLink s) z ∧
    InClassQO C gTwo (put relayLink s) laterWord.val ∧ met C hr hq z := by
  obtain ⟨run,admit,serve,done⟩ := works C hc hr hq _ ok
  have go := (executes_append stepQO motion Coupling.trial _ _).mpr
    ⟨_,motionRun relayLink s,run⟩
  refine ⟨motionRun _ _,run,admit,serve,go,⟨⟨_,go⟩,?_⟩,done⟩
  change calibration gTwo (charge (motion.append Coupling.trial)) ≤ _
  rw [laterKeys]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem immediate (C : NNReal) (hc : 1 ≤ C) (s : Room) :
    InClassQO C gTwo (put relayLink (cutQ relayLink s)) ⟨gTwo,writeServe site⟩ ↔
      Downstream.signal s ≠ zeroJ := by
  constructor
  · rintro ⟨⟨_,_,⟨h,_⟩,_⟩,_⟩
    exact h
  · intro h
    have run := (works C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc) s h).1
    obtain ⟨t,x,y⟩ := (executes_append stepQO motion (writeServe site) _ _).mp run
    have eq := uniqueQ _ x (motionRun relayLink s)
    subst t
    refine ⟨⟨_,y⟩,?_⟩
    change calibration gTwo (charge (writeServe site)) ≤ _
    rw [show charge (writeServe site) = keys from bill_at_every_phase 0 site]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem continuous (s : Room) (h : layer 0 s.1.2) :
    let t := cutQ relayLink s
    cycle3 relayLink (cycle3 relayLink s.1.2) = t.1.2 ∧
    cycle3 relayLink (cycle3 relayLink t.1.2) = (cutQ relayLink t).1.2 := by
  have lap (F : JField) (a : layer 0 F) :
      cycle3 relayLink (cycle3 relayLink F) = twiceQ relayLink F ∧
      layer 0 (twiceQ relayLink F) := by
    obtain ⟨e,b⟩ := autonomous relayLink a
    obtain ⟨g,c⟩ := autonomous relayLink b
    rw [e,g]
    exact ⟨rfl,c⟩
  obtain ⟨e,l⟩ := lap _ h
  exact ⟨e,(lap _ l).1⟩

theorem repeatBill :
    charge (Coupling.trial.append (motion.append Coupling.trial)) = keys ∧
    charge ((motion.append Coupling.trial).append Coupling.trial) = keys := by
  simp only [charge_append,Coupling.cost.1,Coupling.cost.2.1,Finset.empty_union,Finset.union_idempotent,and_self]

end Seeker.Arrival
