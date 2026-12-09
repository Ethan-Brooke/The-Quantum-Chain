import ScaleResult
import FieldContinuation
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
namespace Seeker.LinkedScale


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

def divided (b : Bool) (s : Room) :=
  shiftGrid s (if b then axis true 1 (-1) else axis false 3 1)

theorem sourceFactor (b : Bool) (m : Memory) :
    put relayLink (finalRoom b m) =
      rescale (24,0) (put relayLink (divided b (finalRoom b m))) := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
  change (finalRoom b m).1.2 =
    field (24,0) (if b then axis true 1 (-1) else axis false 3 1)
  cases b
  · rw [(pairValue m).1]
    change _ = field (24,0) (onlyAtJ site site (FieldNetwork.opposed 3 1 0 0))
    rw [← CornerScalar.localized]
    rfl
  · rw [(pairValue m).2]
    change _ = field (24,0) (onlyAtJ site site (FieldNetwork.opposed 0 0 1 (-1)))
    rw [← CornerScalar.localized]
    rfl

theorem rowFloor (v : Num4) :
    0 ≤ weightRow (num (24,0) v) ∧
    (weightRow (num (24,0) v) < 24 → num (24,0) v = ⟨0,0,0,0⟩) := by
  simp only [weightRow,Cost.norm,num,cmul,Num4.ext_iff,zero_mul,sub_zero,add_zero]
  omega

theorem jointFloor (j : TwoWays.Joint2) (N : ℤ)
    (h : fits (joint (24,0) j) N) (lt : N < 24) :
    joint (24,0) j = zeroJ := by
  have e := ((leastRoom _ _).mp h).2.2
  change weightRow (num (24,0) j.1) + weightRow (num (24,0) j.2) ≤ N at e
  obtain ⟨p,f⟩ := rowFloor j.1
  obtain ⟨q,g⟩ := rowFloor j.2
  exact Prod.ext (f (by omega)) (g (by omega))

/-- Any continuation from either actual endpoint preserves the common factor 24.
    Even a word spending more than the three keys cannot divide it away. -/
theorem noSmallOutput (b : Bool) (m : Memory) {g : Ctx} (w : Word Fr gTwo g)
    {y : StQ g} (go : Executes stepQO w (put relayLink (finalRoom b m)) y)
    (p q : V3) (N : ℤ) (h : fits (y.1.1.2 p q) N) (lt : N < 24) :
    y.1.1.2 p q = zeroJ := by
  rw [sourceFactor b m] at go
  obtain ⟨z,_,rfl⟩ := (exactRun (24,0) (by decide) w _ y).mp go
  exact jointFloor (z.1.1.2 p q) N h lt

theorem noReduction (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo) (s : Room) :
    ¬ Executes stepQO w (put relayLink (finalRoom b m)) (put relayLink (small b s)) := by
  intro go
  have e : atSite (small b s) = zeroJ :=
    noSmallOutput b m w go site site 1 ((unitRoom b s 1).mpr le_rfl) (by decide)
  have bad := unitRoom b s 0
  rw [e] at bad
  have f : fits zeroJ 0 := (leastRoom _ _).mpr (by unfold Cost.parity; decide)
  exact (by decide : ¬ (1:ℤ) ≤ 0) (bad.mp f)

end Seeker.LinkedScale
