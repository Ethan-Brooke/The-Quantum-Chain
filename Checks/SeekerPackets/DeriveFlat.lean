import DeriveProfile
import SignRequirement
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
namespace Seeker.Derivation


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

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

def zeroGain : Amp := (0,-4)
def flatCut (a : Bool) (m : Memory) := cutQ flat (start site a m)
def flatWrite (m : Memory) := CornerScalar.state zeroGain (target site m)
def flatFinish (m : Memory) := ServingMotion.finish (flatWrite m)

theorem flatTable (a : Bool) :
    gainPair false (twiceQ flat (source a) site site) =
      CornerScalar.joint zeroGain TwoWays.singlet := by
  cases a <;> rfl

theorem flatResult (a : Bool) (m : Memory) :
    runs (writer site) (flatCut a m) ∧ act (writer site) (flatCut a m) = flatWrite m := by
  constructor
  · change gainPair false (twiceQ flat (source a) site site) ≠ zeroJ
    rw [flatTable]
    decide
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change Function.update (fun _ => false) (pairKey site) true =
      (fun r => decide (r = pairKey site))
    funext r
    by_cases e : r = pairKey site
    · subst r; simp
    · simp [e]
  · change onlyAtJ site site (gainPair false (twiceQ flat (source a) site site)) =
      CornerScalar.field zeroGain (onlyAtJ site site TwoWays.singlet)
    rw [flatTable,CornerScalar.localized]

theorem flatService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) (m : Memory) :
    Executes stepQO trial (loadAt flat flat a m) (put flat (flatFinish m)) ∧
    InClassQO C gTwo (loadAt flat flat a m) ⟨gTwo,trial⟩ ∧
    WriterBoundary.ServesAt C hr (flatCut a m) (flatWrite m) ∧
    satisfies C hr (flatFinish m) ∧
    cls C (flatFinish m) = cls C (ServingMotion.finish (target site m)) := by
  obtain ⟨guard,eq⟩ := flatResult a m
  have service := (FullLinkedService.service_iff C hc hr (flatCut a m)).mpr guard
  rw [eq] at service
  have paid : (flatWrite m).1.1 (pairKey site) = true := by
    change decide (pairKey site = pairKey site) = true
    exact decide_eq_true rfl
  have go : Executes stepQO trial (loadAt flat flat a m) (put flat (flatFinish m)) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,motionRun flat (start site a m),_,⟨guard,congrArg (put flat) eq.symm⟩,
        _,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,service,service.2.2.2.2.2.1,
    CornerScalar.physical C zeroGain (by decide) (g := gTwo) (ServingMotion.finish (target site m))⟩
  change calibration gTwo (charge trial) ≤ _
  rw [cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

def block : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2)) (.nil _)))

def sameWord : Pr gTwo :=
  ⟨⟨gTwo,trial⟩, by
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      (block.append block).append (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ (∅ : Finset _) ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅))))))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem exactTask (C : NNReal) (hr : Respects C) :
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo sameWord.val = keys ∧ calibration gTwo (resource gTwo sameWord.val) = 3 ∧
    ∀ S : Finset (SignRequirement.Task C hr),
      sameWord ∈ Retarget.joints C hr gTwo S ↔ S ⊆ (alignTwo C hr site).carried := by
  have all := SignRequirement.all_families C hr sameWord cost.2.1
  exact ⟨(all _).mpr (Finset.Subset.refl _),cost.2.1,cost.2.2,all⟩

end Seeker.Derivation
