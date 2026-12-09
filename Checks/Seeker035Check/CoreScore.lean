import CoreNeeds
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
namespace Seeker.CoreTest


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

open APFPaper5.K1
open scoped Classical

noncomputable def bookOf {ι : Type} [DecidableEq ι] (C : NNReal) (hq : RespectsQ C)
    (D : ι → QTask C hq) :=
  sourceKeeps (maint gTwo)
    (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
    (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s) D

/-- Rec gTwo ranges over the grid. Compute the party sum on a finite window
    without postulating a finite grid or discarding any required address. -/
noncomputable def window {ι : Type} [DecidableEq ι] (C : NNReal) (hq : RespectsQ C)
    (D : ι → QTask C hq) (w : Rec gTwo → ℝ) (A : Finset (Rec gTwo)) (i j : ι) : ℝ :=
  ∑ r ∈ A, w r * (ind (partyMark (bookOf C hq D) i r) * ind (partyMark (bookOf C hq D) j r))

theorem outside {ι : Type} [DecidableEq ι] (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (D : ι → QTask C hq) (sub : ∀ i, D i ∈ family C hr hq)
    (i : ι) (r : Rec gTwo) (miss : r ∉ keys) :
    partyMark (bookOf C hq D) i r = false := by
  have n : ¬ PartyTo (bookOf C hq D) i r := fun t => miss (partiesStay C hr hq D sub i r t)
  simp [partyMark,n]

theorem everyWindow {ι : Type} [DecidableEq ι] (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (D : ι → QTask C hq) (sub : ∀ i, D i ∈ family C hr hq)
    (w : Rec gTwo → ℝ) (p : Pr gTwo) (full : p ∈ qJoint C hq (family C hr hq)) (i j : ι) :
    window C hq D w (resource gTwo p.val) i j = window C hq D w keys i j := by
  have inc : keys ⊆ resource gTwo p.val :=
    requiredKeys C hr p ((transportJoint C hr hq _ p).mp full)
  symm
  apply Finset.sum_subset inc
  intro r _ miss
  rw [outside C hr hq D sub i r miss]
  simp [ind]

theorem k1Restriction {ι : Type} [Fintype ι] [DecidableEq ι] (C : NNReal) (hq : RespectsQ C)
    (D : ι → QTask C hq) (w : Rec gTwo → ℝ) (i j : ι) :
    window C hq D w keys i j =
      partyScore (fun r : ↥keys => w r.val) (fun S r => bookOf C hq D S r.val) i j := by
  unfold window partyScore atomTable
  exact (Finset.sum_attach keys (fun r => w r *
    (ind (partyMark (bookOf C hq D) i r) * ind (partyMark (bookOf C hq D) j r)))).symm

end Seeker.CoreTest
