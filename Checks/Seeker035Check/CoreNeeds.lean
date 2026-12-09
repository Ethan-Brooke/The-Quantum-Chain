import PairPhase
import Definitions.Def_APFPaper5_K1_SourceScoreAndOwnRecord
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
open SignRequirement (keeper carried)

/-- These are the actual source arguments of the transported joint class. -/
def needed (C : NNReal) (hq : RespectsQ C) (S : Finset (QTask C hq)) :=
  sourceNeeds (maint gTwo)
    (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
    (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s) S

theorem inside (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    {S : Finset (QTask C hq)} (e : S ⊆ family C hr hq) :
    needed C hq S ⊆ (keys : Set (Rec gTwo)) := by
  have q := (transportJoint C hr hq _ sameWord).mpr (exactTask C hr).1
  have serve : sameWord ∈ qJoint C hq S := fun t h => q t (e h)
  intro r h
  have g : r ∈ resource gTwo sameWord.val := h sameWord serve
  rw [(exactTask C hr).2.1] at g
  exact g

/-- Extract the lower bound in SignRequirement.full_bill_fixes_records
    before its upper-bound hypothesis is used. -/
theorem requiredKeys (C : NNReal) (hr : Respects C) (p : Pr gTwo)
    (full : p ∈ Retarget.joints C hr gTwo (carried C hr)) :
    resource gTwo keeper.val ⊆ resource gTwo p.val := by
  let e := Retarget.tasks C hr gTwo
  have required (d : Dist gTwo) (inc : d ∈ heldTwo site) (r : Rec gTwo)
      (reads : Reads gTwo r d.val) : r ∈ resource gTwo p.val := by
    have ht : e.symm d ∈ carried C hr := Finset.mem_map.mpr ⟨d,inc,rfl⟩
    obtain ⟨s,subset,⟨r',inSet,read⟩,_⟩ := full (e.symm d) ht
    change Reads gTwo r' (e (e.symm d)).val at read
    rw [e.apply_symm_apply] at read
    exact (a_distinction_has_one_record gTwo r' r d.val read reads) ▸ subset inSet
  rw [ServingMotion.original_records]
  intro r h
  rcases Finset.mem_union.mp h with grid | places
  · obtain ⟨k,mem,rfl⟩ := Finset.mem_map.mp grid
    obtain rfl := Finset.mem_singleton.mp mem
    exact required (dGridTwo site) (Finset.mem_insert_self ..) _ (the_pairs_record_reads_dGridTwo site)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp places
    exact required (dMarksTwo i) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)) _ (the_places_record_reads_dMarksTwo i)

theorem fullNeeds (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :
    needed C hq (family C hr hq) = (keys : Set (Rec gTwo)) := by
  apply Set.Subset.antisymm (inside C hr hq (Finset.Subset.refl _))
  intro r h p hp
  exact requiredKeys C hr p ((transportJoint C hr hq _ p).mp hp) h

open scoped Classical in
theorem partiesStay {ι : Type} [DecidableEq ι] (C : NNReal) (hr : Respects C)
    (hq : RespectsQ C) (D : ι → QTask C hq) (sub : ∀ i, D i ∈ family C hr hq) :
    ∀ i r, PartyTo (sourceKeeps (maint gTwo)
      (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
      (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s) D) i r → r ∈ keys := by
  classical
  rintro i r ⟨S,yes,_⟩
  unfold sourceKeeps at yes
  have h := of_decide_eq_true yes
  exact inside C hr hq (S := (insert i S).image D) (by
    intro t ht
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ht
    exact sub k) h

end Seeker.CoreTest
