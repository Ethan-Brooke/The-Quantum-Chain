import DeriveProfile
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

theorem patterns (g : Ctx) (F : JField) (U V : LinksQ) (v : DistQ g → Bool) :
    ∃ x : StQ g, x.1.1.2 = F ∧ x.1.2 = (U,V) ∧ ∀ d : DistQ g, d.val x = v d := by
  obtain ⟨x,field,ans⟩ := FormationSelection.every_pattern_at_fixed_field g F
    (fun d => v ((renameQ g).symm d))
  refine ⟨((x.1,U,V),x.2),field,rfl,?_⟩
  intro d
  obtain ⟨d,rfl⟩ := (renameQ g).symm.surjective d
  exact ans d

abbrev QTask (C : NNReal) (hq : RespectsQ C) :=
  ↥(APFB06.physicalDomain (InClassQO C gTwo) (DeltaQ gTwo) (hq gTwo))

abbrev qt (C : NNReal) (hq : RespectsQ C) :=
  APFB06.taskEquiv (InClassQO C gTwo) (DeltaQ gTwo) (hq gTwo)

theorem allTasks (C : NNReal) (hq : RespectsQ C) (x y : StQ gTwo)
    (book : x.1.1.1 = y.1.1.1) (marks : x.2 = y.2) (t : QTask C hq) :
    t.val (APFB01.physicalClass (InClassQO C gTwo) x) =
      t.val (APFB01.physicalClass (InClassQO C gTwo) y) := by
  change (qt C hq t).val x = (qt C hq t).val y
  obtain ⟨d,e⟩ := (qt C hq t).property
  rw [e]
  exact congrFun (SignInputs.listed_of_books_and_marks (x := forgetQ x) (y := forgetQ y) book marks) d

theorem noReadout (C : NNReal) (hc : 1 ≤ C) (hq : RespectsQ C) (b : Bool) (m : Memory) :
    ¬ ∃ f : (QTask C hq → Bool) → Bool, ∀ a,
      f (fun t => t.val (input C flat (plate b) m a)) = probe C (input C flat (plate b) m a) := by
  rintro ⟨f,h⟩
  have eq := funext (allTasks C hq (loadAt flat (plate b) false m)
    (loadAt flat (plate b) true m) rfl rfl)
  have split := (h false).symm.trans ((congrArg f eq).trans (h true))
  rw [decoded C hc,decoded C hc] at split
  cases b <;> contradiction

theorem noEarlyBit (C : NNReal) (hq : RespectsQ C) (L : LinksQ) (m : Memory)
    (F G : JField) (t : QTask C hq) :
    t.val (APFB01.physicalClass (InClassQO C gTwo) (put L ((fun _ => false,F),m))) =
      t.val (APFB01.physicalClass (InClassQO C gTwo) (put L ((fun _ => false,G),m))) :=
  allTasks C hq (put L ((fun _ => false,F),m)) (put L ((fun _ => false,G),m)) rfl rfl t

end Seeker.Derivation
