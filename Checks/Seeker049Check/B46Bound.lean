import B46Table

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
namespace Seeker.Lift046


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

/-- The first lost binary place in a product of factors with indices below m
    is no higher than the content supplied by the defect powers, plus one. -/
theorem loss46 (k L : ℕ) (h : 2^L ≤ 2*k) : L ≤ k/2+1 := by
  have t : ∀ i : ℕ, 2*i ≤ 2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ]
      by_cases z : i = 0
      · subst i; decide
      · omega
  have u : ∀ i : ℕ, 4*i ≤ 2^(i+1) := by
    intro i
    rw [pow_succ]
    have := t i
    omega
  cases L with
  | zero => omega
  | succ i =>
    have := u i
    omega

theorem close46 (b d k L v : ℕ) (h : 2^L ≤ 2*k)
    (one : 3*d+b ≤ v+L) : 3*d+b ≤ v+k/2+1 := by
  have := loss46 k L h
  omega

theorem far46 (b n m d u v w : ℕ) (hb : 5 ≤ b) (big : 2^(b+n) < m)
    (a : d ≤ u+n+1) (c : d ≤ v+n+1) (e : d ≤ w+n+1) :
    3*d+b ≤ u+v+w+(m/2)/2+1 := by
  have bound : ∀ t : ℕ, 5 ≤ t → 4*t+12 ≤ 2^t := by
    intro t h
    induction t, h using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ]; omega
  have est : ∀ i : ℕ, 4*b+12*(i+1) ≤ 2^(b+i) := by
    intro i
    induction i with
    | zero => simpa using bound b hb
    | succ i ih => rw [← Nat.add_assoc,pow_succ]; omega
  have := est n
  omega

end Seeker.Lift046
