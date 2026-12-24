/-
name: APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
title: K1 to K5 and the closing theorem hold on the occupant whose rings and movers are both drawn in marks and whose every hold is a run of crossings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The statements are the tree's own, with this occupant put in for rings made of anything: K1 as in row 5614, K2 as in row 5609, K3 as in row 5607, and K4, K5 and the closing theorem as in row 5606. Each hold is done by a run of crossings of the one drawn form, chosen for it, started settled.
 Proved here: K1_by_crossings, K2_by_crossings, K3_by_crossings, K4_by_crossings, K5_by_crossings, the_closing_theorem_by_crossings.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono cknock)

open APFSib.HeldRingWorld (Hold)

open APFBuilder.OccupantRebuilt (Made)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

variable (gen : Subgroup.closure (Set.range τ) = ⊤)

open APFBuilder.AnyRule APFSib.K1Experiments APFSib.OnMarks

variable [ru : AfterARecord] (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

omit gen in
include ru hC in
theorem K1_by_crossings (he : 0 < e) (n : ℕ) (hn : 1 ≤ n) : K1Says byCrossings e C n := K1_on_any_rings byCrossings e C hC he n hn

omit gen in
include hC in
theorem K2_by_crossings {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (APFBuilder.AddedUp.K2_with_its_carrier_in_forms T hT byCrossings e C hC he hn) := APFBuilder.AddedUp.K2_with_its_carrier_in_forms T hT byCrossings e C hC he hn

omit gen in
theorem K3_by_crossings {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (APFBuilder.AddedUp.K3_in_forms byCrossings e T hT he hn) := APFBuilder.AddedUp.K3_in_forms byCrossings e T hT he hn

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

omit gen in
include hC in
theorem K4_by_crossings {m n : ℕ} (he : 0 < e) (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) :
    type_of% (APFBuilder.AddedUp.K4_for_any_rule byCrossings e he C hC hm hn T₁ h₁ T₂ h₂ T hT) := APFBuilder.AddedUp.K4_for_any_rule byCrossings e he C hC hm hn T₁ h₁ T₂ h₂ T hT

omit gen in
include hC in
theorem K5_by_crossings {n : ℕ} (he : 0 < e) (hn : 2 ≤ n) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    type_of% (APFBuilder.AddedUp.K5_for_any_rule byCrossings e he C hC hn T hT N L hN hL E) := APFBuilder.AddedUp.K5_for_any_rule byCrossings e he C hC hn T hT N L hN hL E

omit gen in
include hC in
theorem the_closing_theorem_by_crossings (he : (0 : ℝ) < e) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) :
    type_of% (APFBuilder.AddedUp.the_closing_theorem_for_any_rule byCrossings e he C hC T hT) := APFBuilder.AddedUp.the_closing_theorem_for_any_rule byCrossings e he C hC T hT

end APFSib.TheMoverDrawn
