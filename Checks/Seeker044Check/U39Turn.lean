import U39Spin
import U39Gauge
import GeometricPackets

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

open APFOne.GeometricPackets (quarter quarter_squared)

theorem relative39 (m : Memory) (b : Bool) (n : ℕ) :
    let w := cross39 (returned m b n)
    cross39 (returned m b (n+2)) = (128*w.2,-128*w.1) := by
  intro w
  rw [retry39,retry39]
  apply Prod.ext <;> simp [advance39,cross39,FieldNetwork.opposed,w] <;> ring

def cell39 (s : Room) := s.1.2 site site

theorem seen39 (m : Memory) (b : Bool) (n : ℕ) :
    cell39 (stage m b (n+1)) = returned m b n := by
  unfold cell39
  rw [keptGrid]
  rfl

theorem inside39 (m : Memory) :
    let j := cell39 (stage m true 2)
    lower39 j = (16,0) ∧ upper39 j = GeometricPackets.quarter (lower39 j) ∧
    GeometricPackets.quarter (upper39 j) = -lower39 j ∧ cross39 j = (0,256) ∧
    cell39 (stage m false 2) = FieldNetwork.opposed 0 0 16 0 := by
  dsimp only
  rw [seen39,seen39,second39,second39]
  exact ⟨rfl,rfl,quarter_squared (16,0),rfl,rfl⟩

/-- A supplied sign control, changing only the first coordinate of the first
    factor of B. Neither a third authorized input obligation nor an extra tick. -/
def control39 (m : Memory) : Room :=
  ((fun _ => false, onlyAtJ site site
    (TwoWays.pairOf ⟨-1,0,1,0⟩ ⟨-1,0,1,0⟩)),m)

def negStage (m : Memory) : ℕ → Room
  | 0 => control39 m
  | n+1 => finishAt T (negStage m n)

theorem negativeFirst (m : Memory) :
    proj T (control39 m) = FieldNetwork.opposed 4 4 0 4 := by
  unfold proj control39
  dsimp only
  rw [bothRows,ReturnForm.transfer,ReturnForm.transfer,matrixT.1,matrixT.2]
  rfl

def reverse39 (j : TwoWays.Joint2) :=
  FieldNetwork.opposed (-j.1.y) (-j.1.z) j.2.r j.2.x

theorem controlLaw (m : Memory) (n : ℕ) :
    proj T (negStage m n) = reverse39 (returned m true n) := by
  induction n with
  | zero => rw [negStage,negativeFirst,first39]; rfl
  | succ n ih =>
    let j := returned m true n
    have f : (negStage m (n+1)).1.2 =
        FieldNetwork.launch (-j.1.y) (-j.1.z) j.2.r j.2.x := by
      rw [negStage,(finishData T _).1,ih]
      rfl
    rw [repeatFormula T _ _ _ _ _ f,matrixT.1,matrixT.2,retry39]
    apply Prod.ext <;> apply Num4.ext <;>
      simp [j,reverse39,advance39,FieldNetwork.opposed] <;> ring

end Seeker.Fixed039
