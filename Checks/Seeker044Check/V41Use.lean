import V41Split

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

/-- A signed separation in admission needs no mark instruction in its test.
    This is a suffix theorem. The original service prefix is never stripped. -/
theorem separator41 (C : NNReal) {h : Ctx} (w : Word Fr gTwo h) (x y : StQ gTwo)
    (mem : x.2 = y.2) (yes : InClassQO C gTwo x ⟨h,w⟩)
    (no : ¬ InClassQO C gTwo y ⟨h,w⟩) :
    charge (strip41 w) ⊆ charge w ∧
    InClassQO C gTwo x ⟨_,strip41 w⟩ ∧ ¬ InClassQO C gTwo y ⟨_,strip41 w⟩ := by
  obtain ⟨marks,grid⟩ := (factors41 w x x.2).mp yes.1
  refine ⟨noDearer41 w,⟨grid,?_⟩,?_⟩
  · have less : calibration gTwo (charge (strip41 w)) ≤ calibration gTwo (charge w) :=
      Nat.cast_le.mpr (Finset.card_le_card (noDearer41 w))
    exact less.trans yes.2
  · intro hy
    apply no
    exact ⟨(factors41 w y y.2).mpr ⟨mem ▸ marks,hy.1⟩,yes.2⟩

theorem signUse41 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) {h : Ctx}
    (w : Word Fr gTwo h) (paid : charge w ⊆ keys)
    (yes : InClassQO C gTwo (seat T (stage m true (n+1))) ⟨h,w⟩)
    (no : ¬ InClassQO C gTwo (seat T (negStage m (n+1))) ⟨h,w⟩) :
    let prefixW := Tube038.times (n+1)
    let shortW := prefixW.append (strip41 w)
    charge shortW = keys ∧ calibration gTwo (charge shortW) = 3 ∧
    InClassQO C gTwo (loadAt T T true m) ⟨_,shortW⟩ ∧
    ¬ InClassQO C gTwo (seat T (control39 m)) ⟨_,shortW⟩ := by
  intro prefixW shortW
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨_,_,_,_,_,_,_,⟨_,mem⟩,_⟩ := bothSigns C hc m n
  obtain ⟨sub,go,stop⟩ := separator41 C w _ _ mem yes no
  have price : charge shortW = keys := by
    rw [show shortW = (Tube038.times (n+1)).append (strip41 w) from rfl,charge_append,billT]
    exact Finset.union_eq_left.mpr (Finset.Subset.trans sub paid)
  have ok : calibration gTwo (charge shortW) ≤ cap C gTwo := by
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨price,by rw [price]; exact ServingMotion.exact_bill site,⟨?_,ok⟩,?_⟩
  · obtain ⟨z,tail⟩ := go.1
    exact ⟨z,(executes_append stepQO prefixW _ _ _).mpr
      ⟨_,(every C hc hr hq T m true (n+1)).1,tail⟩⟩
  · rintro ⟨⟨z,run⟩,_⟩
    obtain ⟨mid,a,b⟩ := (executes_append stepQO prefixW (strip41 w) _ _).mp run
    have e := uniqueQ prefixW a (negativeRun C hc hr hq m (n+1)).1
    subst mid
    exact stop ⟨⟨z,b⟩,go.2⟩

end Seeker.Round041
