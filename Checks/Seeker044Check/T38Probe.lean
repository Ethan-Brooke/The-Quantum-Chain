import TrackFinish
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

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

abbrev T := tubeFormLinks

theorem matrixT :
    col1 T = ⟨0,-4,2,2⟩ ∧ col2 T = ⟨0,0,-2,-2⟩ := ⟨rfl,rfl⟩

def outT (b : Bool) := if b then FieldNetwork.opposed (-4) (-4) 0 4
  else FieldNetwork.opposed 0 0 0 4

theorem firstT (m : Memory) (b : Bool) :
    proj T (start site b m) = outT b := by
  cases b
  · rw [(firstFormula T m).1,matrixT.1,matrixT.2]; rfl
  · rw [(firstFormula T m).2,matrixT.1,matrixT.2]; rfl

def other (b : Bool) := APFBridge.reading T CoreTest.six.1 site site false (testVec b)

theorem bothEffects (m : Memory) (b : Bool) :
    readP T b = 16 ∧ other b = (if b then 32 else 0) ∧
    let F := (finishAt T (start site b m)).1.2 site site
    TurnRule3.weight F.1 = other b ∧ TurnRule3.weight F.2 = readP T b := by
  have q : readP T b = 16 ∧ other b = (if b then 32 else 0) := by
    cases b <;> exact ⟨rfl,rfl⟩
  refine ⟨q.1,q.2,?_⟩
  rw [(finishData _ _).1,firstT,q.1,q.2]
  cases b <;> exact ⟨rfl,rfl⟩

def ready (s : Room) : Prop :=
  ∃ a b c d : ℤ, s.1.2 = FieldNetwork.launch a b c d ∧ (c ≠ 0 ∨ d ≠ 0)

theorem firstReady (m : Memory) (b : Bool) :
    proj T (start site b m) ≠ zeroJ ∧ ready (finishAt T (start site b m)) := by
  constructor
  · rw [firstT]; cases b <;> decide
  · unfold ready
    rw [(finishData _ _).1,firstT]
    cases b
    · exact ⟨0,0,0,4,rfl,by decide⟩
    · exact ⟨-4,-4,0,4,rfl,by decide⟩

theorem stays (s : Room) (h : ready s) :
    proj T s ≠ zeroJ ∧ ready (finishAt T s) := by
  obtain ⟨a,b,c,d,f,n⟩ := h
  have e := repeatFormula T s a b c d f
  rw [matrixT.1,matrixT.2] at e
  have t : proj T s = FieldNetwork.opposed (-2*a+2*b) (-2*a-2*b) (4*d) (-4*c) := by
    rw [e]
    apply Prod.ext <;> apply Num4.ext <;> simp [FieldNetwork.opposed] <;> ring
  constructor
  · rw [t]
    intro eq
    have x : 4*d = 0 := congrArg (fun j => j.2.r) eq
    have y : -4*c = 0 := congrArg (fun j => j.2.x) eq
    omega
  · unfold ready
    rw [(finishData _ _).1,t]
    exact ⟨-2*a+2*b,-2*a-2*b,4*d,-4*c,rfl,by omega⟩

end Seeker.Tube038
