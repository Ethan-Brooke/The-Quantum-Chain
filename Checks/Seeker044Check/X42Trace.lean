import X42Step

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)
theorem shadow42 {A B : Joint2} (nb : ¬ break42 A B)
    {c d : GCtx} (w : Word TiedGrid.Fr c d)
    (x y : StQ (c,twoModulators)) (a : aligned42 A B c x.1 y.1)
    (paid : charge (liftGrid twoModulators w) ⊆ keys)
    (go : possible41 (liftGrid twoModulators w) x) :
    possible41 (liftGrid twoModulators w) y := by
  induction w with
  | nil => exact ⟨_,rfl⟩
  | cons f w ih =>
    rw [liftGrid,head41] at go ⊢
    have front := advance42 nb f x.1 y.1 a (Finset.Subset.trans Finset.subset_union_left paid) go.1
    exact ⟨front.1,ih _ _ front.2 (Finset.Subset.trans Finset.subset_union_right paid) go.2⟩

def separates42 (C : NNReal) (x y : StQ gTwo) :=
  ∃ (h : Ctx) (w : Word Fr gTwo h), charge w ⊆ keys ∧ InClassQO C gTwo x ⟨h,w⟩ ∧
    ¬ InClassQO C gTwo y ⟨h,w⟩

theorem necessary42 (C : NNReal) (x y : StQ gTwo) {A B : Joint2}
    (m : memoryEq x y) (tx : x.1.2 = (T,T)) (ty : y.1.2 = (T,T))
    (a : x.1.1.2 = onlyAtJ site site A) (b : y.1.1.2 = onlyAtJ site site B)
    (la : live42 A) (lb : live42 B) (e : separates42 C x y) :
    break42 A B := by
  obtain ⟨h,w,bill,yes,no⟩ := e
  obtain ⟨sub,go,stop⟩ := separator41 C w x y m.2 yes no
  by_contra nb
  have init := restart42 A B (.start la lb) x.1 y.1 m.1 tx ty a b
  exact stop ⟨shadow42 nb (trace41 w) x y init (Finset.Subset.trans sub bill) go.1,go.2⟩

end Seeker.Kernel042
