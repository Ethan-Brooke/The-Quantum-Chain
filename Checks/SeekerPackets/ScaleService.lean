import ScaleWords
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

theorem sameTask (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (n : Amp) (nz : n ≠ (0,0)) (x : StQ gTwo) :
    met C hr hq (rescale n x) ↔ met C hr hq x := by
  unfold met
  rw [physical C n nz]

theorem fullWriter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (n : Amp) (nz : n ≠ (0,0)) (s : Room) :
    WriterBoundary.ServesAt C hr (state n s) (state n (act (writer site) s)) ↔
      WriterBoundary.ServesAt C hr s (act (writer site) s) := by
  rw [← ordinary n (writer site) s,FullLinkedService.service_iff C hc hr,
    FullLinkedService.service_iff C hc hr]
  exact (can (writer site) (rescale n (put relayLink s))).symm.trans
    ((guarded n nz (writer site) (put relayLink s)).trans (can (writer site) (put relayLink s)))

theorem server (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (n : Amp) (nz : n ≠ (0,0)) (x y : StQ gTwo) :
    let P := (FirstPairRecord.fullProtocol site).val
    (Executes stepQO P.2 x y →
      Executes stepQO P.2 (rescale n x) (rescale n y)) ∧
    (InClassQO C gTwo (rescale n x) P ↔ InClassQO C gTwo x P) ∧
    (WriterBoundary.ServesAt C hr (forgetQ (rescale n x))
        (forgetQ (actQO (writer site) (rescale n x))) ↔
      WriterBoundary.ServesAt C hr (forgetQ x) (forgetQ (actQO (writer site) x))) ∧
    (met C hr hq (rescale n y) ↔ met C hr hq y) ∧
    resource gTwo P = keys ∧ calibration gTwo (resource gTwo P) = 3 := by
  intro P
  refine ⟨fun go => (exactRun n nz _ x _).mpr ⟨_,go,rfl⟩,?_,?_,sameTask C hr hq n nz y,
    bill_at_every_phase 0 site,?_⟩
  · rw [profile C n nz]
  · rw [successor]
    exact fullWriter C hc hr n nz (forgetQ x)
  · have e : resource gTwo P = keys := bill_at_every_phase 0 site
    rw [e]
    exact ServingMotion.exact_bill site

end Seeker.LinkedScale
