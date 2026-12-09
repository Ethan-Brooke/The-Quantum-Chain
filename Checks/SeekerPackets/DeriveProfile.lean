import DeriveMotion
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case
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

def flat : LinksQ := fun _ _ => 0
theorem flatReal : RealLinks flat := fun _ _ => Or.inl rfl

theorem allSigns (C : NNReal) (U V : LinksQ) (u : RealLinks U) (v : RealLinks V) (m : Memory) :
    InClassQO C gTwo (loadAt U V false m) = InClassQO C gTwo (loadAt U V true m) := by
  funext ⟨d,w⟩
  have flip (b : Bool) : InClassQO C gTwo (loadAt U V b m) ⟨d,w⟩ →
      InClassQO C gTwo (loadAt U V (!b) m) ⟨d,w⟩ := by
    rintro ⟨⟨y,go⟩,price⟩
    obtain ⟨j,r⟩ := allWords w 0 ⟨u,v⟩ go
    rw [rawSwap] at r
    exact ⟨⟨_,r⟩,price⟩
  exact propext ⟨flip false,flip true⟩

theorem allProfiles (C : NNReal) (U V : LinksQ) (m : Memory)
    (u : ¬ OddLoop U) (v : ¬ OddLoop V) :
    InClassQO C gTwo (loadAt U V false m) = InClassQO C gTwo (loadAt U V true m) := by
  obtain ⟨g,l,f⟩ := trivialize U u
  obtain ⟨k,r,h⟩ := trivialize V v
  funext W
  exact propext ((anchoredAdmission C W U V g k l r false m).symm.trans
    ((iff_of_eq (congrFun (allSigns C _ _ f h m) W)).trans
      (anchoredAdmission C W U V g k l r true m)))

def input (C : NNReal) (U V : LinksQ) (m : Memory) (a : Bool) :=
  APFB01.physicalClass (InClassQO C gTwo) (loadAt U V a m)

theorem physicalNeedsTurn (C : NNReal) (U V : LinksQ) (m : Memory)
    (diff : input C U V m false ≠ input C U V m true) : OddLoop U ∨ OddLoop V := by
  by_contra h
  exact diff (Quot.sound (allProfiles C U V m (fun e => h (.inl e)) (fun e => h (.inr e))))

theorem originalProfile (C : NNReal) (m : Memory) :
    InClass C gTwo (start site false m) = InClass C gTwo (start site true m) := by
  funext W
  rw [← Quarter.at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds,
      ← Quarter.at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds]
  exact congrFun (allSigns C flat flat flatReal flatReal m) W

theorem originalClass (C : NNReal) (m : Memory) :
    APFB01.physicalClass (InClass C gTwo) (start site false m) =
    APFB01.physicalClass (InClass C gTwo) (start site true m) :=
  Quot.sound (originalProfile C m)

noncomputable def probe (C : NNReal) :
    APFB01.PhysicalState (InClassQO C gTwo) → Bool := by
  classical
  refine Quot.lift (fun x => decide (InClassQO C gTwo x ⟨gTwo,trial⟩)) ?_
  intro x y h
  change InClassQO C gTwo x = InClassQO C gTwo y at h
  rw [h]

theorem decoded (C : NNReal) (hc : 1 ≤ C) (b a : Bool) (m : Memory) :
    probe C (input C flat (plate b) m a) = decide (b = a) := by
  classical
  change decide (InClassQO C gTwo (put (plate b) (start site a m)) ⟨gTwo,trial⟩) = _
  simp [selected C hc]

theorem physicalSplit (C : NNReal) (hc : 1 ≤ C) (b : Bool) (m : Memory) :
    input C flat (plate b) m false ≠ input C flat (plate b) m true := by
  intro eq
  have h := congrArg (probe C) eq
  rw [decoded C hc,decoded C hc] at h
  cases b <;> contradiction

end Seeker.Derivation
