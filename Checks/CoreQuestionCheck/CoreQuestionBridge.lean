/-
APF check file beside the tree (session EthanBrooke-01WrrBvu, Sib, 2026-12-07; not gated, not reviewed; not a row)
name: APFSib_core_question_at_the_receivers_site_the_bridge_test_whose_effects_need_i_is_the_reading_that_decides_the_second_service
statement: in words. At the receiver's site, with the Seeker's specified bridge test (the six-tick word, his
 outcome) on the two products A and B: 1. through relayLink the bridge's effects generate an algebra closed under
 multiplying by i (Sib's equivalence of 3 December, fed his witness); the test reads 32 on A and 0 on B. 2. Through
 flat links the effects do not generate i times one (Sib, 3 December, at nought links); the test reads 16 and 16.
 3. On each of the two backgrounds and each product, the test's reading is positive exactly when the unchanged
 second service is admitted (his sameTrials). So the bridge reading that needs the complex unit is the same
 reading that decides the receiver's second service: A passes and B is blocked through relayLink, both pass flat.
status: A check file. It imports the pinned library seeker_packets_033_2026-12-07 (record 133) and the Seeker's
 035 check sources, which rule 14 bars as premises of a Ledger admission. It narrows gap 1 of the builder's NOTE
 445 for this one test at this one site; it does not say the receiver's place is held to the far end, and it does
 not say the task selects this test. Every statement is about SUPPLIED worlds.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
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
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale

namespace APFSib.CoreQuestion
open Seeker.CoreTest
open APFOne.Quarter (InClassQO)

theorem at_the_receivers_site_the_bridge_test_whose_effects_need_i_is_the_reading_that_decides_the_second_service
    (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    (∀ M ∈ Algebra.adjoin ℝ (Set.range (APFBridge.effOf Seeker.Downstream.relayLink site)),
      Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (APFBridge.effOf Seeker.Downstream.relayLink site))) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (APFBridge.effOf flat site)) ∧
    readP Seeker.Downstream.relayLink false = 32 ∧ readP Seeker.Downstream.relayLink true = 0 ∧
    readP flat false = 16 ∧ readP flat true = 16 ∧
    ∀ L, L = Seeker.Downstream.relayLink ∨ L = flat → ∀ b,
      (0 < readP L b ↔ InClassQO C gTwo (loadAt flat L b m) ⟨gTwo, twice⟩) :=
  ⟨(APFSib.BridgeComplex.the_algebra_the_bridges_effects_generate_is_closed_under_i_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over
      _ _).mpr sibWitness,
   APFSib.BridgeComplex.at_nought_links_the_bridges_effects_do_not_generate_the_complex_unit site,
   scores.1, scores.2.1, scores.2.2.1, scores.2.2.2,
   fun L hL b => (sameTrials C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
     (APFOne.Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc) b m).1 L hL⟩

end APFSib.CoreQuestion

#print axioms APFSib.CoreQuestion.at_the_receivers_site_the_bridge_test_whose_effects_need_i_is_the_reading_that_decides_the_second_service
