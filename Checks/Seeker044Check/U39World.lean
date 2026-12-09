import U39Turn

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

theorem negativeGrid (m : Memory) (n : ℕ) :
    (negStage m (n+1)).1.2 = onlyAtJ site site (reverse39 (returned m true n)) := by
  rw [negStage,(finishData T _).1,controlLaw]

theorem validControl (m : Memory) (n : ℕ) : proj T (negStage m n) ≠ zeroJ := by
  rw [controlLaw]
  intro e
  exact live39 m true n (congrArg lower39 e)

theorem negativeRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) :
    Executes stepQO (times n) (seat T (control39 m)) (seat T (negStage m n)) ∧
    serveT C hr hq T (negStage m n) := by
  refine ⟨?_,original C hc hr hq T _ (validControl m n)⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (executes_append stepQO (times n) Coupling.trial _ _).mpr
      ⟨_,ih,(original C hc hr hq T _ (validControl m n)).1⟩

theorem phaseControl (m : Memory) :
    let j := cell39 (negStage m 2)
    lower39 j = (16,0) ∧ upper39 j = -GeometricPackets.quarter (lower39 j) ∧
    cross39 j = (0,-256) := by
  dsimp only [cell39]
  rw [negativeGrid,second39]
  exact ⟨rfl,rfl,rfl⟩

theorem equalPower (m : Memory) (n : ℕ) :
    measured (cell39 (stage m true (n+1))) = measured (cell39 (negStage m (n+1))) ∧
    cross39 (cell39 (negStage m (n+1))) = -cross39 (cell39 (stage m true (n+1))) := by
  rw [seen39]
  have e : cell39 (negStage m (n+1)) = reverse39 (returned m true n) := by
    unfold cell39
    rw [negativeGrid]
    rfl
  rw [e]
  have shape (j : TwoWays.Joint2) :
      measured (gainPair false j) = measured (reverse39 (gainPair false j)) ∧
      cross39 (reverse39 (gainPair false j)) = -cross39 (gainPair false j) := by
    constructor <;> apply Prod.ext <;>
      simp [measured,gainPair,reverse39,FieldNetwork.opposed,TurnRule3.weight,cross39] <;> ring
  unfold returned proj
  exact shape _

end Seeker.Fixed039
