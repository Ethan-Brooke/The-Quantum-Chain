import E49Chart
import E49Inlet
import E49Joined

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
namespace Seeker.Carry049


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046 Seeker.Filter047 Seeker.Pull048

open APFPaper6.TwoWays (Joint2)
open APFSib.CarryingAndTheKnock (toC cm add4 det2)

def way49 (m : Memory) (b : Bool) (n : ℕ) := back49 (packet49 m b n)

theorem present49 (m : Memory) (b : Bool) (n : ℕ) :
    chart49 (way49 m b n) = packet49 m b n := (inverse49 _).2

theorem actualWay49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (b : Bool) (n : ℕ) :
    put49 (stage m b (n+1)) (chart49 (way49 m b n)) = stage m b (n+1) ∧
    way49 m b (n+1) = atHome T (way49 m b n) ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    serveT C hr hq T (stage m b (n+1)) ∧ met C hr hq (finish45 m b (n+1)) ∧
    charge (Tube038.times (n+2)) = keys ∧ calibration gTwo (charge (Tube038.times (n+2))) = 3 ∧
    InClassQO C gTwo (loadAt T T b m) ⟨gTwo,Tube038.times (n+2)⟩ := by
  obtain ⟨a,e,rest⟩ := joined49 C hc hr hq m b n
  rw [present49]
  refine ⟨a,?_,rest⟩
  have f := bridge49 (way49 m b n)
  rw [present49,← e] at f
  exact (congrArg back49 f.symm).trans (inverse49 _).1

theorem inputVsRetained49 (m : Memory) (b : Bool) :
    way49 m b 0 ≠ b44 b ∧
    way49 m b 0 ≠ atHome T (b44 b) := by
  unfold way49 packet49
  rw [first39,site49]
  cases b <;> decide

theorem knockOnWay49 (q : Num4) :
    chart49 (atHome T (iTurn q)) = iTurn (next49 (chart49 q)) := by
  have f : chart49 (iTurn q) = iTurn (chart49 q) := by
    apply Num4.ext <;> simp [chart49,iTurn_apply]; ring
  rw [bridge49,f,(sign49 _).2]

end Seeker.Carry049
