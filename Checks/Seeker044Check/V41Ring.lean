import V41Use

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
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.Round041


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
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

open APFOne.RelativeRecombination (represented)

theorem oneRing41 (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    (held2 : held (readsCell (secondOf m))) (b : Bool) :
    let x := start site b m
    let y := start site b (knockSecond m)
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let w := Word.cons secondKnock Coupling.trial
    stepQO gTwo gTwo secondKnock (seat T x) (seat T y) ∧
    firstOf y.2 = firstOf x.2 ∧
    (APFPaper5.K3.crossRe (represented y) ≠ APFPaper5.K3.crossRe (represented x) ∨
     APFPaper5.K3.crossIm (represented y) ≠ APFPaper5.K3.crossIm (represented x)) ∧
    serveT C hr hq T x ∧ serveT C hr hq T y ∧
    Executes stepQO w (seat T x) (seat T (finishAt T y)) ∧
    InClassQO C gTwo (seat T x) ⟨gTwo,w⟩ ∧
    (finishAt T y).1 = (finishAt T x).1 ∧
    charge w = keys ∧ calibration gTwo (charge w) = 3 := by
  intro x y hr hq w
  have go : stepQO gTwo gTwo secondKnock (seat T x) (seat T y) :=
    ⟨trivial,Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two m).2.symm⟩
  have srv := original C hc hr hq T y (firstReady (knockSecond m) b).1
  have run : Executes stepQO w (seat T x) (seat T (finishAt T y)) := ⟨_,go,srv.1⟩
  have price : charge w = keys := by
    change keptFrag gTwo gTwo gTwo secondKnock ∪ charge Coupling.trial = _
    rw [Coupling.cost.2.1]
    exact Finset.union_eq_right.mpr (Dispatch.wireCost knockSecondWire)
  refine ⟨go,(genuineCycle m held2).1 1,
    APFMark.Wired.in_one_context_one_two_or_three_knocks_of_one_place_alone_change_a_cross_term
    m held2 1 (by decide) (by decide),original C hc hr hq T x (firstReady m b).1,srv,run,
    ⟨⟨_,run⟩,?_⟩,rfl,price,?_⟩
  · change calibration gTwo (charge w) ≤ _
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [price]; exact ServingMotion.exact_bill site

theorem supplied41 :
    ∃ m : Memory, held (readsCell (secondOf m)) :=
  ⟨_,(RelativeRecombination.ready_supply (occTwo site)).2⟩

end Seeker.Round041
