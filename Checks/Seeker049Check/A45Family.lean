import Z44Link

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
namespace Seeker.Reuse045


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044

theorem allFamilies45 (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (w : Pr gTwo) (pay : resource gTwo w.val = keys) (S : Finset (QTask C hq)) :
    w ∈ qJoint C hq S ↔ S ⊆ family C hr hq := by
  let e := carry C hr hq
  let R := S.map e.symm.toEmbedding
  have id : mapped C hr hq R = S := by
    ext t
    simp [mapped,R,e]
  rw [← id,transportJoint,SignRequirement.all_families C hr w pay]
  exact (Finset.map_subset_map).symm

theorem noExtra45 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (S : Finset (QTask C hq)) (w : Pr gTwo)
    (full : w ∈ qJoint C hq (family C hr hq))
    (pay : calibration gTwo (resource gTwo w.val) ≤ 3) (more : w ∈ qJoint C hq S) :
    S ⊆ family C hr hq ∧ sameWord ∈ qJoint C hq S ∧
    resource gTwo w.val = resource gTwo sameWord.val ∧ Cost.cheapest C hr hq sameWord := by
  have exactPrice : resource gTwo w.val = keys :=
    SignRequirement.full_bill_fixes_records C hr w ((transportJoint C hr hq _ w).mp full) pay
  have sub := (allFamilies45 C hr hq w exactPrice S).mp more
  have bill : resource gTwo sameWord.val = keys := Coupling.cost.2.1
  exact ⟨sub,(allFamilies45 C hr hq _ bill S).mpr sub,exactPrice.trans bill.symm,
    (Cost.keyMin C hc hr hq _).mpr bill⟩

def view45 (C : NNReal) (hq : RespectsQ C) (x : StQ gTwo) (t : QTask C hq) :=
  t.val (APFB01.physicalClass (InClassQO C gTwo) x)

theorem equal45 (C : NNReal) (hq : RespectsQ C) {x y : StQ gTwo} (h : memoryEq x y) :
    view45 C hq x = view45 C hq y := funext (allTasks C hq _ _ h.1 h.2)

end Seeker.Reuse045
