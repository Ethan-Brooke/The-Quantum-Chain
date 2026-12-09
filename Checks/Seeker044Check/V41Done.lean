import V41Walk
import V41Ring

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

theorem compare41 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ n : ℕ, n < 2 → serveT C hr hq T (stage m true n) ∧ serveT C hr hq T (negStage m n)) ∧
    carried41 C hr hq (loadAt T T true m) (stage m true 2) resultP ∧
    carried41 C hr hq (seat T (control39 m)) (negStage m 2) resultN ∧
    charge long41 = keys ∧ calibration gTwo (charge long41) = 3 ∧
    memoryEq (seat T (end41 (stage m true 2))) (seat T (end41 (negStage m 2))) ∧
    measured (cell39 (end41 (stage m true 2))) = (655360,32768) ∧
    measured (cell39 (end41 (negStage m 2))) = (655360,1343488) := by
  intro hr hq
  have a := pathRun41 C hc hr hq _ _ _ (every C hc hr hq T m true 2).1
    (fields41 m).1 contrast41.2.2.1
  have d := pathRun41 C hc hr hq _ _ _ (negativeRun C hc hr hq m 2).1
    (fields41 m).2 contrast41.2.2.2
  have same := memoryRun long41 (x := loadAt T T true m) (y := seat T (control39 m))
    ⟨rfl,rfl⟩ a.1 d.1
  have localize (s : Room) (j : TwoWays.Joint2) (e : s.1.2 = onlyAtJ site site j) :
      measured (cell39 s) = measured j := by
    unfold cell39
    rw [e]
    rfl
  exact ⟨(exactTask C hr).1,(fixedFamily C hc hr hq m).2.1,
    fun n _ => ⟨(every C hc hr hq T m true n).2,(negativeRun C hc hr hq m n).2⟩,
    a,d,total41.1,total41.2,same,(localize _ _ a.2.2.2).trans contrast41.1,
    (localize _ _ d.2.2.2).trans contrast41.2.1⟩

/-- The two outputs even differ in which slot is larger, invariant under
    any independent choice of nonzero common scale on each final field. -/
theorem ordering41 (j : TwoWays.Joint2) (a b : ℤ) (nz : (a,b) ≠ (0,0)) :
    (TurnRule3.weight (joint (a,b) j).1 < TurnRule3.weight (joint (a,b) j).2 ↔
      TurnRule3.weight j.1 < TurnRule3.weight j.2) := by
  have k (v : Num4) : TurnRule3.weight (num (a,b) v) =
      (a^2+b^2)*TurnRule3.weight v := by
    simp [num,cmul,TurnRule3.weight]
    ring
  have pos : 0 < a^2 + b^2 := by
    by_cases e : a = 0
    · have n : b ≠ 0 := fun h => nz (Prod.ext e h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)
  simp only [joint,k]
  exact mul_lt_mul_iff_right₀ pos

theorem crossed41 :
    TurnRule3.weight resultP.2 * 41 = TurnRule3.weight resultN.2 ∧
    TurnRule3.weight resultP.2 < TurnRule3.weight resultP.1 ∧
    TurnRule3.weight resultN.1 < TurnRule3.weight resultN.2 := by decide

end Seeker.Round041
