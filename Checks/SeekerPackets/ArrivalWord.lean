import TwoSitesVacuum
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
namespace Seeker.Arrival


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
set_option maxHeartbeats 20000000

def laterWord : Pr gTwo :=
  ⟨⟨gTwo,motion.append Coupling.trial⟩, by
    let six := Derivation.block.append Derivation.block
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      six.append (six.append (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2))
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ (∅ : Finset _) ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪
      (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅))))))))))))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem laterKeys : charge (motion.append Coupling.trial) = keys := by
  rw [charge_append,Coupling.cost.1,Finset.empty_union,Coupling.cost.2.1]

theorem sameRequirements (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :
    laterWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    laterWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ S : Finset (SignRequirement.Task C hr),
      laterWord ∈ Retarget.joints C hr gTwo S ↔ sameWord ∈ Retarget.joints C hr gTwo S) ∧
    resource gTwo laterWord.val = resource gTwo sameWord.val ∧
    calibration gTwo (resource gTwo laterWord.val) = 3 := by
  have all := SignRequirement.all_families C hr laterWord laterKeys
  have yes := (all _).mpr (Finset.Subset.refl _)
  refine ⟨yes,(transportJoint C hr hq _ laterWord).mpr yes,fun S =>
    (all S).trans ((exactTask C hr).2.2.2 S).symm,laterKeys.trans Coupling.cost.2.1.symm,?_⟩
  change calibration gTwo (charge (motion.append Coupling.trial)) = 3
  rw [laterKeys]
  exact ServingMotion.exact_bill site

theorem fixedTail (w : Word Fr gTwo gTwo) :
    motion.append w = Coupling.trial ↔ w = writeServe site := by
  constructor
  · intro e
    simpa [Coupling.trial,motion,three,Word.append] using e
  · rintro rfl; rfl

theorem distinctTail : Coupling.trial ≠ writeServe site := by
  intro e
  cases e

end Seeker.Arrival
