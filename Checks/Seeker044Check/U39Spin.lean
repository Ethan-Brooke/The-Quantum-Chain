import T38Record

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
namespace Seeker.Fixed039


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038

/-- Index zero denotes the first completed service. -/
def returned (m : Memory) (b : Bool) (n : ℕ) := proj T (stage m b n)
def upper39 (j : TwoWays.Joint2) : Amp := (j.1.y,j.1.z)
def lower39 (j : TwoWays.Joint2) : Amp := (j.2.r,j.2.x)
def advance39 (j : TwoWays.Joint2) :=
  FieldNetwork.opposed (-2*j.1.y+2*j.1.z) (-2*j.1.y-2*j.1.z) (4*j.2.x) (-4*j.2.r)

theorem keptGrid (m : Memory) (b : Bool) (n : ℕ) :
    (stage m b (n+1)).1.2 = onlyAtJ site site (returned m b n) :=
  (finishData T (stage m b n)).1

theorem first39 (m : Memory) (b : Bool) : returned m b 0 = outT b := firstT m b

theorem retry39 (m : Memory) (b : Bool) (n : ℕ) :
    returned m b (n+1) = advance39 (returned m b n) := by
  have gen (s : Room) : proj T (finishAt T s) = advance39 (proj T s) := by
    let j := proj T s
    have f : (finishAt T s).1.2 = FieldNetwork.launch j.1.y j.1.z j.2.r j.2.x :=
      (finishData T s).1
    rw [repeatFormula T _ _ _ _ _ f,matrixT.1,matrixT.2]
    apply Prod.ext <;> apply Num4.ext <;>
      simp [j,advance39,FieldNetwork.opposed] <;> ring
  exact gen (stage m b n)

theorem second39 (m : Memory) (b : Bool) : returned m b 1 =
    if b then FieldNetwork.opposed 0 16 16 0 else FieldNetwork.opposed 0 0 16 0 := by
  rw [show (1:ℕ) = 0+1 from rfl,retry39,first39]
  cases b <;> rfl

theorem shared39 (m : Memory) (n : ℕ) :
    lower39 (returned m false n) = lower39 (returned m true n) := by
  induction n with
  | zero => rw [first39,first39]; rfl
  | succ n ih =>
    rw [retry39,retry39]
    exact congrArg (fun v : Amp => ((4*v.2,-4*v.1) : Amp)) ih

theorem live39 (m : Memory) (b : Bool) (n : ℕ) :
    lower39 (returned m b n) ≠ (0,0) := by
  induction n with
  | zero => rw [first39]; cases b <;> decide
  | succ n ih =>
    rw [retry39]
    simp only [lower39,advance39,FieldNetwork.opposed,ne_eq,Prod.mk.injEq] at ih ⊢
    omega

theorem moves39 (m : Memory) (b : Bool) (n : ℕ) :
    lower39 (returned m b (n+1)) ≠ lower39 (returned m b n) := by
  have h := live39 m b n
  rw [retry39]
  simp only [lower39,advance39,FieldNetwork.opposed,ne_eq,Prod.mk.injEq] at h ⊢
  omega

end Seeker.Fixed039
