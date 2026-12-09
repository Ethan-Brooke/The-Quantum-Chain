import CouplingPaths
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case
import CouplingService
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
namespace Seeker.Coupling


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

open APFOne.Quarter (turnLinksAll gaugeQO turnWay
  what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn)
open APFSib.Links (turnJointAt jointPow_zeroJ)

theorem anchored (g : V3 → Count) (z : g site = 0) (a s : Bool) :
    turnWay s g (source a) = source a := by
  cases s
  · rw [Quarter.turnWay_false]
    funext p q
    by_cases e : p = site ∧ q = site
    · obtain ⟨rfl,rfl⟩ := e
      simp only [turnJointAt,z]
      rfl
    · simp [turnJointAt,source,onlyAtJ,e,jointPow_zeroJ]
  · rw [Quarter.turnWay_true]
    funext p q
    by_cases e : p = site ∧ q = site
    · obtain ⟨rfl,rfl⟩ := e
      simp only [turnJointAt,z]
      rfl
    · simp [turnJointAt,source,onlyAtJ,e,jointPow_zeroJ]

theorem anchoredAdmission (C : NNReal) (W : WordFrom Fr gTwo) (U V : LinksQ)
    (g h : V3 → Count) (l : g site = 0) (r : h site = 0) (a : Bool) (m : Memory) :
    InClassQO C gTwo (loadAt (turnLinksAll g U) (turnLinksAll h V) a m) W ↔
    InClassQO C gTwo (loadAt U V a m) W := by
  have x : gaugeQO true g (loadAt U V a m) = loadAt (turnLinksAll g U) V a m :=
    Prod.ext (Prod.ext (Prod.ext rfl (anchored g l a true)) rfl) rfl
  have y : gaugeQO false h (loadAt (turnLinksAll g U) V a m) =
      loadAt (turnLinksAll g U) (turnLinksAll h V) a m :=
    Prod.ext (Prod.ext (Prod.ext rfl (anchored h r a false)) rfl) rfl
  rw [← y,what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn,
    ← x,what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn]

theorem needsOddLoop (C : NNReal) {d : Ctx} (w : Word Fr gTwo d) (budget : charge w ⊆ keys)
    (U V : LinksQ) (m : Memory)
    (sep : ¬ (InClassQO C gTwo (loadAt U V false m) ⟨d,w⟩ ↔
      InClassQO C gTwo (loadAt U V true m) ⟨d,w⟩)) :
    OddLoop U ∨ OddLoop V := by
  by_contra h
  obtain ⟨g,l,u⟩ := trivialize U (fun e => h (.inl e))
  obtain ⟨f,r,v⟩ := trivialize V (fun e => h (.inr e))
  apply sep
  exact (anchoredAdmission C _ U V g f l r false m).symm.trans
    ((signsBlind C w budget _ _ u v m).trans (anchoredAdmission C _ U V g f l r true m))

end Seeker.Coupling
