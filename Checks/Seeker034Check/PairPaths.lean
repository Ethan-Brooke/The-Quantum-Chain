import PairRead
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
namespace Seeker.PairedRead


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

/-- Restrict the first tick for analysis only. No restriction occurs in trial. -/
def ray (pos : Bool) (f : Field) : Field := fun q =>
  if decide (0 < q.y) = pos then tickThrough 1 (relayLink 1) f q else nilRow

def path (pos : Bool) (f : Field) : Num4 :=
  pass (tickThrough 0 (relayLink 0) (tickThrough 2 (relayLink 2) (ray pos f))) site

theorem rayMix (pos : Bool) (d : Num4) (f g : Field) :
    ray pos (mix d f g) = mix d (ray pos f) (ray pos g) := by
  funext q
  unfold ray
  rw [mixThrough]
  by_cases e : decide (0 < q.y) = pos
  · simp only [e,if_true,mix]
  · simp [e,mix,opOn,cmul,nadd,nilRow]

theorem pathLin (pos : Bool) (u : Num4) :
    path pos (MarkGrid.onlyAt site u) = opOn (path pos north) (path pos south) u := by
  rw [expandAt]
  unfold path
  rw [rayMix,mixThrough,mixThrough,passMix]
  rfl

theorem bases :
    path true north = ⟨-2,0,2,0⟩ ∧ path false north = ⟨0,-2,2,0⟩ ∧
    path true south = ⟨0,-2,0,2⟩ ∧ path false south = ⟨-2,0,0,-2⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

def piece (pos : Bool) (j : TwoWays.Joint2) :=
  gainPair false (path pos (MarkGrid.onlyAt site j.1),path pos (MarkGrid.onlyAt site j.2))

theorem splitLaw (j : TwoWays.Joint2) (m : Memory) :
    Downstream.signal (roomOf j m) = TwoWays.jadd (piece true j) (piece false j) := by
  rw [observe]
  unfold piece
  simp only [pathLin,bases.1,bases.2.1,bases.2.2.1,bases.2.2.2]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [gainPair,lin,kept,FieldNetwork.opposed,TwoWays.jadd,opOn,cmul,nadd] <;> ring

end Seeker.PairedRead
