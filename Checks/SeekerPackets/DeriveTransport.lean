import DeriveFlat
import DeriveNames
import Theorems.Thm_APFOne_the_quarter_turn_one_world_meets_every_declared_form_in_every_context_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
import SignInputs
import SignRequirement
import RecordedTaskSelection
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

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

noncomputable def carry (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :
    SignRequirement.Task C hr ≃ QTask C hq :=
  (Retarget.tasks C hr gTwo).trans ((renameQ gTwo).symm.trans (qt C hq).symm)

theorem sameReading (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (t : SignRequirement.Task C hr) (x : StQ gTwo) :
    (carry C hr hq t).val (APFB01.physicalClass (InClassQO C gTwo) x) =
      t.val (cls C (forgetQ x)) := by
  change (qt C hq (carry C hr hq t)).val x = _
  rw [carry,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

noncomputable def mapped (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (S : Finset (SignRequirement.Task C hr)) :=
  S.map (carry C hr hq).toEmbedding

abbrev qJoint (C : NNReal) (hq : RespectsQ C) :=
  APFB06.extensionalJoint (maint gTwo)
    (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
    (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s)

theorem transportJoint (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (S : Finset (SignRequirement.Task C hr)) (p : Pr gTwo) :
    p ∈ qJoint C hq (mapped C hr hq S) ↔ p ∈ Retarget.joints C hr gTwo S := by
  have name (t : SignRequirement.Task C hr) :
      renameQ gTwo (qt C hq (carry C hr hq t)) = Retarget.tasks C hr gTwo t := by
    rw [carry,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  constructor
  · intro mem t ht
    have witness := mem (carry C hr hq t) (Finset.mem_map.mpr ⟨t,ht,rfl⟩)
    simp only [name] at witness
    exact witness
  · intro mem u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hu
    simp only [Equiv.toEmbedding_apply,name]
    exact mem t ht

noncomputable def family (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :=
  mapped C hr hq (alignTwo C hr site).carried

def met (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (x : StQ gTwo) :=
  ∀ t ∈ family C hr hq, t.val (APFB01.physicalClass (InClassQO C gTwo) x) = true

theorem resultTransfer (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (x : StQ gTwo) (done : satisfies C hr (forgetQ x)) : met C hr hq x := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hu
  exact (sameReading C hr hq t x).trans (done t ht)

end Seeker.Derivation
