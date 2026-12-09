import CostMinimum
import Definitions.Def_APFB07a_ProtocolBinding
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
namespace Seeker.Cost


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
set_option maxHeartbeats 22000000

def bareGrid : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2
def pairRead : Word Fr gTwo gTwo := liftGrid twoModulators bareGrid
def flyFor (late : Bool) := if late then motion.append motion else motion
def joined (late : Bool) := (flyFor late).append (pairRead.append (leg (!late)))

/-- Two genuine grid-then-marks protocols. Only the final service has a marks stage. -/
def candidate (late : Bool) : Pr gTwo :=
  ⟨⟨gTwo,joined late⟩, by
    let six := Derivation.block.append Derivation.block
    let coast := fun b : Bool => if b then six.append six else six
    let gw := (coast late).append (bareGrid.append ((coast (!late)).append bareGrid))
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,by cases late <;> rfl⟩
    intro r hr
    have key : r = pairKey site := by
      cases late
      · change r ∈ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))))))))))))))))))))) at hr
        simpa using hr
      · change r ∈ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))))))))))))))))))))) at hr
        simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem candidateKeys (late : Bool) : charge (joined late) = keys := by
  have free : charge (flyFor late) = ∅ := by
    cases late <;> simp [flyFor,charge_append,Coupling.cost.1]
  have sub : charge pairRead ⊆ keys := by
    let last : Word Fr gTwo gTwo := liftMarks (0,0) (APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val.2
    have eq : charge (pairRead.append last) = keys := bill_at_every_phase 0 site
    rw [charge_append] at eq
    exact eq ▸ Finset.subset_union_left
  rw [joined,charge_append,free,Finset.empty_union,charge_append,Reuse.price,Finset.union_eq_right.mpr sub]

theorem bothCandidates (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (late : Bool) : cheapest C hr hq (candidate late) ∧ bill (candidate late) = 3 :=
  ⟨(keyMin C hc hr hq _).mpr (candidateKeys late),atKeys (candidateKeys late)⟩

end Seeker.Cost
