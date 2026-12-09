import MatchValues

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
namespace Seeker.ClosureTest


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
open Seeker.CoreTest

theorem serveTwice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (m : Memory) :
    let x := start site b m
    let y := finishAt alt x
    let z := finishAt alt y
    Executes stepQO Coupling.trial (put alt x) (put alt y) ∧
    WriterBoundary.ServesAt C hr (cutQ alt x) (act (writer site) (cutQ alt x)) ∧
    met C hr hq (put alt y) ∧
    Executes stepQO Coupling.trial (put alt y) (put alt z) ∧
    WriterBoundary.ServesAt C hr (cutQ alt y) (act (writer site) (cutQ alt y)) ∧
    met C hr hq (put alt z) ∧
    Executes stepQO twice (put alt x) (put alt z) ∧
    InClassQO C gTwo (put alt x) ⟨gTwo,twice⟩ ∧
    charge twice = keys ∧ calibration gTwo (charge twice) = 3 := by
  intro x y z
  have nf : one b ≠ zeroJ := by cases b <;> decide
  have ns : two b ≠ zeroJ := by cases b <;> decide
  have f : proj alt x ≠ zeroJ := fun h => nf ((keptAlt b m).1.symm.trans h)
  have s : proj alt y ≠ zeroJ := fun h => ns ((keptAlt b m).2.symm.trans h)
  obtain ⟨u,_,p1,q1⟩ := runAt C hc hr hq alt x f
  obtain ⟨v,_,p2,q2⟩ := runAt C hc hr hq alt y s
  exact ⟨u,p1,q1,v,p2,q2,(executes_append stepQO Coupling.trial Coupling.trial _ _).mpr
    ⟨_,u,v⟩,(secondTest C hc hr hq alt x f).mpr s,priceTwice⟩


end Seeker.ClosureTest
