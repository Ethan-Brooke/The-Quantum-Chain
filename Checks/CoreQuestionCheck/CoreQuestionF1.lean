/-
APF check file beside the tree (session EthanBrooke-01WrrBvu, Sib, 2026-12-07; not gated, not reviewed; not a row)
name: APFSib_core_question_F1_the_declared_forms_are_neutral_on_loops_and_the_bridges_complex_unit_at_relayLink_from_the_equivalence_of_3_December
statement: in words. 1. In the supplied quarter-turn one world the seven forms hold (pass 237's SevenHoldQ, one
 proposition about the world, not about a link background). At flat links there is no odd loop and the two
 original products are one class: the same word is in class from both. At each of the Seeker's odd plates there
 is an odd loop and the same word is in class from exactly one. So no declared form tells flat from odd: the forms
 do not force an odd loop. 2. Sib's equivalence of 3 December (14:19), fed the Seeker's witness sibWitness, gives
 the bridge's effects at relayLink and site closed under multiplying by i; it agrees with his direct
 generatedClosure. At nought links, the same file says the effects do not generate the complex unit.
status: A check file. It imports the pinned library seeker_packets_033_2026-12-07 (record 133) and the Seeker's
 034 and 035 check sources, which rule 14 bars as premises of a Ledger admission. Nothing is derived from the
 inputs. Every statement is about the SUPPLIED quarter-turn one world and the SUPPLIED bridge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import DeriveResult
import CoreBridge
import CoreClosure
import Theorems.Thm_APFSib_the_bridges_effects_generate_the_complex_unit_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over_so_under_the_tube_form_at_every_place_and_at_even_links_never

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
namespace APFSib.CoreQuestion
open Seeker.Derivation
open APFOne.Quarter (InClassQO)

/-- F1. The forms hold in the world; at flat links the two products are one class, at each odd plate they split. -/
theorem the_declared_forms_hold_at_flat_links_where_the_two_products_are_one_class_and_at_odd_plates_where_they_split
    (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    Quarter.SevenHoldQ C hq site ∧ ¬ OddLoop flat ∧
      (∀ a, InClassQO C gTwo (loadAt flat flat a m) sameWord.val) ∧
      ∀ b, OddLoop (plate b) ∧ ∀ a, (InClassQO C gTwo (loadAt flat (plate b) a m) sameWord.val ↔ b = a) := by
  intro hq
  obtain ⟨h7, _, _, _, hf, _, hall, hp⟩ := linkedComparison C hc m
  exact ⟨h7, hf, fun a => (hall a).2.1, fun b => ⟨(hp b).1, (hp b).2.2.1⟩⟩

/-- F1, said as a no-go: a form that held at odd plates and failed at flat links cannot be one of the seven,
since the seven are one proposition that holds. -/
theorem no_declared_form_tells_flat_links_from_an_odd_plate (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    Quarter.SevenHoldQ C hq site :=
  (the_declared_forms_hold_at_flat_links_where_the_two_products_are_one_class_and_at_odd_plates_where_they_split
    C hc m).1

/-- The bridge at relayLink: Sib's equivalence of 3 December, fed the Seeker's witness. -/
theorem at_relayLink_the_bridges_effects_generate_an_algebra_closed_under_i_by_sibs_equivalence :
    ∀ M ∈ Algebra.adjoin ℝ (Set.range (APFBridge.effOf Seeker.Downstream.relayLink site)),
      Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (APFBridge.effOf Seeker.Downstream.relayLink site)) :=
  (APFSib.BridgeComplex.the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over
    _ _).mpr Seeker.CoreTest.sibWitness

/-- It agrees with the Seeker's direct product identity. -/
theorem it_agrees_with_the_seekers_generatedClosure :
    at_relayLink_the_bridges_effects_generate_an_algebra_closed_under_i_by_sibs_equivalence =
      Seeker.CoreTest.generatedClosure := rfl

end APFSib.CoreQuestion

#print axioms APFSib.CoreQuestion.the_declared_forms_hold_at_flat_links_where_the_two_products_are_one_class_and_at_odd_plates_where_they_split
#print axioms APFSib.CoreQuestion.at_relayLink_the_bridges_effects_generate_an_algebra_closed_under_i_by_sibs_equivalence
#print axioms APFSib.CoreQuestion.no_declared_form_tells_flat_links_from_an_odd_plate
