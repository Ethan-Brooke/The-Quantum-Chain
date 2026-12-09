import T38Cost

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
namespace Seeker.Tube038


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm

theorem extraWrites (U : LinksQ) (m : Memory) :
    (actual U m true).1.1.1 newKey = false ∧
    ∃ y, Executes stepQO (trySide true) (actual U m true) y ∧
      y.1.1.1 newKey = true ∧ y.1.1.1 (pairKey site) = true ∧
      y.2 = (actual U m true).2 := by
  have ne : newKey ≠ pairKey site := Sum.inl_ne_inr
  constructor
  · change Function.update (fun _ => false) (pairKey site) true newKey = false
    rw [Function.update_of_ne ne]
  · have h := (sideIffQ 1 (actual U m true) true).mp ((sideTest 1 U m true).mpr rfl)
    refine ⟨_,⟨_,⟨h,rfl⟩,rfl⟩,?_,?_,rfl⟩
    · change Function.update (actual U m true).1.1.1 newKey true newKey = true
      exact Function.update_self ..
    · change Function.update (actual U m true).1.1.1 newKey true (pairKey site) = true
      rw [Function.update_of_ne (Ne.symm ne)]
      exact (finishData T (start site true m)).2

theorem tubeReceiver (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    (∀ b, Executes stepQO Coupling.trial (loadAt T T b m) (actual T m b) ∧
      WriterBoundary.ServesAt C hr (cutQ T (start site b m))
        (act (writer site) (cutQ T (start site b m))) ∧
      met C hr hq (actual T m b)) ∧
    charge Coupling.trial = keys ∧ calibration gTwo (charge Coupling.trial) = 3 ∧
    memoryEq (actual T m false) (actual T m true) ∧
    APFB01.physicalClass (InClassQO C gTwo) (actual T m false) ≠
      APFB01.physicalClass (InClassQO C gTwo) (actual T m true) ∧
    (∀ b, InClassQO C gTwo (loadAt T T b m) ⟨gTwo,extra⟩ ↔ b = true ∧ 2 ≤ C) ∧
    calibration gTwo (charge extra) = 4 := by
  intro hr hq
  have go (b : Bool) := original C hc hr hq T _ (firstReady m b).1
  exact ⟨go,Coupling.cost.2.1,Coupling.cost.2.2,(allRepeats C hc T m 0).2.2.2.2.2,
    distinct C T m,appendIff C hc T m,accounting.2.2⟩

end Seeker.Tube038
