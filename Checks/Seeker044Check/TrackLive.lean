import ReturnCriterion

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
namespace Seeker.ReturnForm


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
open Seeker.CoreTest Seeker.ClosureTest

theorem firstLiveA (L : LinksQ) (m : Memory) (a : low (pick L m false) ≠ 0) :
    pick L m false ≠ zeroJ := fun e => a (congrArg low e)

theorem secondLiveA (L : LinksQ) (m : Memory)
    (a : low (pick L m false) ≠ 0) (z : low (pick L m true) = 0) :
    proj L (finishAt L (start site false m)) ≠ zeroJ := by
  obtain ⟨f,g⟩ := firstFormula L m
  have t := (finishData L (start site false m)).1
  rw [f] at t
  unfold pick at a z
  rw [f] at a
  rw [g] at z
  have hr : (col2 L).r = (col1 L).r := by
    have e : -(col1 L).r + (col2 L).r = 0 := congrArg Prod.fst z
    omega
  have hx : (col2 L).x = (col1 L).x := by
    have e : -(col1 L).x + (col2 L).x = 0 := congrArg Prod.snd z
    omega
  intro h
  have u := repeatFormula L (finishAt L (start site false m)) ((col1 L).y+(col2 L).y) ((col1 L).z+(col2 L).z) (-(col1 L).r-(col2 L).r) (-(col1 L).x-(col2 L).x) t
  rw [u] at h
  have v := congrArg low h
  simp only [hr,hx,low,FieldNetwork.opposed,zeroJ,Prod.ext_iff] at v
  rw [hr,hx] at a
  obtain ⟨r,i⟩ := v
  have d : (col1 L).r * (col1 L).x = 0 := by linarith
  rcases mul_eq_zero.mp d with h1|h1
  · have h2 : (col1 L).x = 0 := by rw [h1] at r; nlinarith
    exact a (by simp [low,FieldNetwork.opposed,h1,h2])
  · have h2 : (col1 L).r = 0 := by rw [h1] at r; nlinarith
    exact a (by simp [low,FieldNetwork.opposed,h1,h2])

theorem aContinues (C : NNReal) (hc : 1 ≤ C) (L : LinksQ) (m : Memory)
    (a : low (pick L m false) ≠ 0) (z : low (pick L m true) = 0) :
    InClassQO C gTwo (loadAt flat L false m) ⟨gTwo,twice⟩ :=
  (secondTest C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
    (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc)
    L (start site false m) (firstLiveA L m a)).mpr (secondLiveA L m a z)

end Seeker.ReturnForm
