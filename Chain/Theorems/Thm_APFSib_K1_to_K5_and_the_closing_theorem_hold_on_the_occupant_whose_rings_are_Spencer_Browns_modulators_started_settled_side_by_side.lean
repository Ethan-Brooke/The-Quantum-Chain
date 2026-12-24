/-
name: APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_are_Spencer_Browns_modulators_started_settled_side_by_side
title: K1 to K5 and the closing theorem hold on the occupant whose rings are Spencer-Brown's modulators, started settled, side by side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. modulators_side_by_side_are_held_rings: what call 8 says of a context, proved of this one from the calculus (C6). Every pair of outputs is met at every ring. A knock feeds each
  output into the other of its ring, turning one of them over. Two knocks turn every output over, so they bring none back, and four bring all back. Marks 3 and 7 tell a ring's
  settled Boolean states apart.
 2. K1_on_marks, K2_on_marks, K3_on_marks, K4_on_marks, K5_on_marks, the_closing_theorem_on_marks: rows 5603, 5609, 5607 and 5606, with that occupant put in for rings made of anything.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 Settled is here a Boolean fixed point of the eight marks (C6). Two raw drawings that differ can have the same eight values (Auditor 318), so states are told apart as settled Boolean
 states and no more. The score of a family is its members' own scores added up (record 276, on its fixed fragment). The rule for what follows a kept record is left open (record 269).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K1_holds_on_the_occupant_drawn_in_modulators_with_every_premise_proved_but_a_positive_price_and_room_for_the_whole_drawing
import Theorems.Thm_APFBuilder_With_the_added_up_score_Paper_5s_carrier_is_made_of_the_occupants_raw_forms_and_K2_holds_with_that_carrier_said_and_with_families_said_in_forms
import Theorems.Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open
import Theorems.Thm_APFBuilder_With_the_added_up_score_K3_holds_in_forms_with_the_circle_exact_and_at_any_numbers_the_two_ended_score_is_the_bills_and_no_more

set_option autoImplicit false

namespace APFSib.OnMarks

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt APFBuilder.AnyRule Matrix

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant APFMark.Inside APFMark.Wired

/-- **1. What call 8 says of a context, proved of modulators side by side.** -/
theorem modulators_side_by_side_are_held_rings (N : ℕ) :
    (∀ o : Outs N, ∃ z : Fin N → MarkRing, ∀ r b, outR (z r) b = o (r, b)) ∧
    (∀ z : MarkRing, outR (knockR z) true = outR z false ∧ outR (knockR z) false = !outR z true) ∧
    (∀ (z : MarkRing) b, outR (knockR (knockR z)) b = !outR z b ∧ outR (knockR (knockR (knockR (knockR z)))) b = outR z b) ∧
    ∀ z z' : MarkRing, (∀ b, outR z b = outR z' b) → readsCell z.1 = readsCell z'.1 := by
  refine ⟨fun o => ?_, fun z => ⟨by simp [outR_knock], by simp [outR_knock]⟩, fun z b => by cases b <;> simp [outR_knock], fun z z' h => ?_⟩
  · choose z h0 h1 using fun r => every_two_outputs_are_met (o (r, false)) (o (r, true))
    exact ⟨z, fun r b => by cases b; exacts [h0 r, h1 r]⟩
  · exact APFOccupant.HeldRing.marks_3_and_7_tell_held_states_apart _ _ z.2 z'.2 (h false) (h true)

variable [ru : AfterARecord] (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include ru hC in
theorem K1_on_marks (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) : K1Says ofMarks e C n := K1_on_any_rings ofMarks e C hC he n hn

include hC in
theorem K2_on_marks {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (APFBuilder.AddedUp.K2_with_its_carrier_in_forms T hT ofMarks e C hC he hn) := APFBuilder.AddedUp.K2_with_its_carrier_in_forms T hT ofMarks e C hC he hn

theorem K3_on_marks {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (APFBuilder.AddedUp.K3_in_forms ofMarks e T hT he hn) := APFBuilder.AddedUp.K3_in_forms ofMarks e T hT he hn

include hC in
theorem K4_on_marks {m n : ℕ} (he : 0 < e) (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    type_of% (APFBuilder.AddedUp.K4_for_any_rule ofMarks e he C hC hm hn T₁ h₁ T₂ h₂ T hT) := APFBuilder.AddedUp.K4_for_any_rule ofMarks e he C hC hm hn T₁ h₁ T₂ h₂ T hT

include hC in
theorem K5_on_marks {n : ℕ} (he : 0 < e) (hn : 2 ≤ n) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    type_of% (APFBuilder.AddedUp.K5_for_any_rule ofMarks e he C hC hn T hT N L hN hL E) := APFBuilder.AddedUp.K5_for_any_rule ofMarks e he C hC hn T hT N L hN hL E

include hC in
theorem the_closing_theorem_on_marks (he : (0 : ℝ) < e) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    type_of% (APFBuilder.AddedUp.the_closing_theorem_for_any_rule ofMarks e he C hC T hT) := APFBuilder.AddedUp.the_closing_theorem_for_any_rule ofMarks e he C hC T hT

end APFSib.OnMarks
