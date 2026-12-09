import PairPhase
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
namespace Seeker.CoreTest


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

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

/-- The designated actual alignment of pass 237 lives at gOne.
    It cannot be silently identified with either of the two-modulator trials. -/
theorem contextCheck (C : NNReal) (hq : RespectsQ C) (v : V3)
    (a : APFB06.OriginalAlignment (InClassQO C gTwo)
      (APFB06.physicalDomain (InClassQO C gTwo) (DeltaQ gTwo) (hq gTwo))) :
    (⟨gTwo,a⟩ ∉ Quarter.actualJointQ C hq v) := by
  intro h
  have e := congrArg Sigma.fst (Set.mem_singleton_iff.mp h)
  have z : (1 : Nat) = 0 := congrArg (fun g : Ctx => g.2.dims.1) e
  contradiction

theorem fixedFamily (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    Cost.cheapest C hr hq sameWord ∧ Cost.bill sameWord = 3 ∧
    (∀ w, Cost.cheapest C hr hq w → resource gTwo w.val = keys) ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 ∧
    (∀ b, Executes stepQO Coupling.trial (loadAt flat flat b m) (put flat (flatFinish m)) ∧
      InClassQO C gTwo (loadAt flat flat b m) sameWord.val ∧
      WriterBoundary.ServesAt C hr (flatCut b m) (flatWrite m) ∧
      met C hr hq (put flat (flatFinish m)) ∧
      InClassQO C gTwo (loadAt flat flat b m) ⟨gTwo,twice⟩) ∧
    (∃ y, Executes stepQO Coupling.trial (put flat (flatFinish m)) y ∧ met C hr hq y) := by
  have orig := (exactTask C hr).1
  refine ⟨orig,(transportJoint C hr hq _ _).mpr orig,(bothMinimum C hc hr hq).1,
    Cost.atKeys (exactTask C hr).2.1,fun w => (keyMin C hc hr hq w).mp,
    Coupling.cost.2.1,priceTwice.1,priceTwice.2,?_,(flatContinues C hc hr hq false m).2⟩
  intro b
  obtain ⟨go,ad,srv,done,_⟩ := flatService C hc hr b m
  exact ⟨go,ad,srv,resultTransfer C hr hq _ done,(flatContinues C hc hr hq b m).1⟩

/-- Even selecting the full family from all the listed tasks cannot
    require differing readings on these two successful outputs. -/
theorem acrossBackground (C : NNReal) (hc : 1 ≤ C) (hq : RespectsQ C) (m : Memory)
    (a b : Bool) :
    memoryEq (put flat (flatFinish m)) (endpoint m b) ∧
    (∀ t : QTask C hq, t.val (APFB01.physicalClass (InClassQO C gTwo)
          (put flat (flatFinish m))) = t.val (APFB01.physicalClass (InClassQO C gTwo) (endpoint m b))) ∧
    (InClassQO C gTwo (loadAt flat flat a m) ⟨gTwo,twice⟩ ∧
      (InClassQO C gTwo (loadAt flat relayLink b m) ⟨gTwo,twice⟩ ↔ b = false)) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have eq := memoryRun Coupling.trial (x := loadAt flat flat a m) (y := loadAt flat relayLink b m) ⟨rfl,rfl⟩
    (flatService C hc hr a m).1 (Downstream.reaches C hc b m)
  exact ⟨eq,allTasks C hq _ _ eq.1 eq.2,(flatContinues C hc hr hq a m).1,
    singleBill C hc b m⟩

end Seeker.CoreTest
