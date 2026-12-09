import DeriveOriginal
import DeriveTransport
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
open APFPaper6.TwoWaysGrid (tiedAt)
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

/-- The installed historical gTwo claim stands on the named alignment.
The SAME complete protocol with the original suffix succeeds on both products. -/
theorem fullControl (C : NNReal) (hc : 1 ≤ C) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let A := Retarget.alignment C hr site (tiedAt site)
    Retarget.Proposed C hr {⟨gTwo,A⟩} ∧
    A.carrier = cls C (occTwo site) ∧
    sameWord ∈ Retarget.joints C hr gTwo A.carried ∧
    pKeepTwo site ∈ Retarget.joints C hr gTwo A.carried ∧
    sameWord.val = ⟨gTwo,motion.append (writeServe site)⟩ ∧
    resource gTwo sameWord.val = keys ∧ calibration gTwo (resource gTwo sameWord.val) = 3 ∧
    FirstPairRecord.rawJoint false ≠ FirstPairRecord.rawJoint true ∧
    cls C (flatWrite (occTwo site).2) = A.carrier ∧
    ∀ m : Memory, cls C (start site false m) = cls C (start site true m) ∧
      ∀ a : Bool, Executes step trial (start site a m) (flatFinish m) ∧
        InClass C gTwo (start site a m) sameWord.val ∧
        WriterBoundary.ServesAt C hr (flatCut a m) (flatWrite m) ∧
        satisfies C hr (flatFinish m) ∧
        cls C (flatFinish m) = cls C (ServingMotion.finish (target site m)) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨policy,carrier,_,_,keeper⟩ := FirstPairRecord.at_scoped_witness C hc site false
  obtain ⟨full,keysEq,bill,_⟩ := exactTask C hr
  refine ⟨policy,carrier,full,keeper,rfl,keysEq,bill,FirstPairRecord.distinct_products,
    CornerScalar.physical C zeroGain (by decide) (g := gTwo) (occTwo site),
    fun m => ⟨originalClass C m,fun a => ?_⟩⟩
  obtain ⟨run,admit,_,_,serve,done,final⟩ := originalRun C hc hr a m
  exact ⟨run,admit,serve,done,final⟩

/-- The quarter model uses the same process and the transported full support.
Its historical SevenHoldQ statement has a separate gOne alignment. -/
theorem linkedComparison (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    Quarter.SevenHoldQ C hq site ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    resource gTwo sameWord.val = keys ∧ calibration gTwo (resource gTwo sameWord.val) = 3 ∧
    ¬ OddLoop flat ∧
    input C flat flat m false = input C flat flat m true ∧
    (∀ a, Executes stepQO trial (loadAt flat flat a m) (put flat (flatFinish m)) ∧
      InClassQO C gTwo (loadAt flat flat a m) sameWord.val ∧ met C hr hq (put flat (flatFinish m))) ∧
    ∀ b, OddLoop (plate b) ∧ input C flat (plate b) m false ≠ input C flat (plate b) m true ∧
      (∀ a, InClassQO C gTwo (loadAt flat (plate b) a m) sameWord.val ↔ b = a) ∧
      Executes stepQO trial (loadAt flat (plate b) b m) (put (plate b) (finishQ m)) ∧
      met C hr hq (put (plate b) (finishQ m)) := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨full,ks,bill,_⟩ := exactTask C hr
  refine ⟨Quarter.the_quarter_turn_one_world_meets_seven_forms_in_every_context C hc site,
    (transportJoint C hr hq _ sameWord).mpr full,ks,bill,noTurn,
    Quot.sound (allSigns C flat flat flatReal flatReal m),?_,?_⟩
  · intro a
    obtain ⟨go,admit,_,done,_⟩ := flatService C hc hr a m
    exact ⟨go,admit,resultTransfer C hr hq _ done⟩
  · intro b
    exact ⟨plateOdd b,physicalSplit C hc b m,fun a => selected C hc b a m,
      execute b m,resultTransfer C hr hq _ (fullServer C hc hr b m).2.1⟩

end Seeker.Derivation
