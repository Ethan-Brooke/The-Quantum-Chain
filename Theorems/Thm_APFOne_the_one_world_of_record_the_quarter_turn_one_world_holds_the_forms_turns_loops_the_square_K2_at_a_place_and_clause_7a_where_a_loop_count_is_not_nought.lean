/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_world_of_record_the_quarter_turn_one_world_holds_the_forms_turns_loops_the_square_K2_at_a_place_and_clause_7a_where_a_loop_count_is_not_nought
title: The one world of record. The quarter-turn one world meets every declared form in every context, a turn carries every word, and at even links it is the one world; a state is reached from even links by turns exactly when every loop count is nought; after any turns at the occupant the square fits no assignment; under call 35, K2's clauses 4, 6, 8, 10 and 12 hold at a place, and the world of two ways at a place lies inside its algebra there; at even links no word of a way tells a number from its mirror at a place, so the strong form of clause 7 (a) fails there, while with one link of count one four completed contexts tell a way's numbers apart up to a complex multiple
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 11:06 Pacific: "can we import the new stuff to the one world? why
 have two... lets build a single one that holds all the rules". Passes 237, 240, 242, 244 and 245; Sib's K2 files
 at a place, her clause 8 and clause 7 (a) files; call 35 (Sib's ruling record of 10:15).
status: Every statement is about the SUPPLIED quarter-turn one world, its supplied fragments, and the maps of a
 joint at a place. Nothing is derived from the inputs. Clause 4 to 12 at a place are at even links and the origin;
 clause 7 (a) with the link is for one way; the joint with the link is not typed.
statement: in words.
 1. The quarter-turn one world meets every declared form in every context; a turn of a way made place by place
    carries every word; and at even links what can follow is the one world's.
 2. A state is reached from even links by a list of turns exactly when every loop count of both ways is nought.
 3. After any turns at the occupant, no assignment of the nine readings fits every family read from its tie.
 4. Under call 35, K2's clauses 4, 6, 8, 10 and 12 hold at a place of the one world, at even links.
 5. Every fragment of the world of two ways at a place acts by a map in the one world's algebra there, so that
    world lies inside the one world at a place.
 6. At even links, no word of one way's ticks, makings and common quarter turns, read by a making at the origin,
    tells a number from its mirror.
 7. The number with both parts one and the number with the part against turned over are not complex multiples;
    yet in the world of two ways at a place some completed context tells the matching joints apart.
 8. With one link of count one, two numbers of weight not nought with the same four record shares are complex
    multiples of each other.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight, a state or
 a share is a probability.
-/
import Theorems.Thm_APFOne_at_even_links_no_word_tells_a_ways_number_from_its_mirror_at_a_place_and_with_one_link_of_count_one_four_contexts_tell_it_apart_up_to_a_complex_multiple
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought_and_at_such_a_state_what_can_follow_is_the_one_worlds

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation Matrix Complex APFSib.Place APFOne.AtAPlace

namespace APFOne.Quarter

/-- 1 to 8. The one world of record. -/
theorem the_one_world_of_record (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    (SevenHoldQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := APFOne.Ctx) (D := DistQ) (P := APFOne.Pr) (R := APFOne.Res)
        (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ
        (fun _ _ => True) (fun g => ((APFOne.cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
      (∀ (w : Bool) (n : V3 → ZMod 4) (g : APFOne.Ctx) (x : StQ g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (gaugeQO w n x) W ↔ InClassQO C g x W) ∧
      (∀ (g : APFOne.Ctx) (x : APFOne.St g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (evenQO x) W ↔ APFOne.InClass C g x W)) ∧
    (∀ (c : APFOne.Ctx) (x : StQ c),
      (∃ (y : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))),
        x = turns.foldr (fun wg z => gaugeQO wg.1 wg.2 z) (evenQO y)) ↔
        ∀ k k' q, loopCount x.1.2.1 k k' q = 0 ∧ loopCount x.1.2.2 k k' q = 0) ∧
    (∀ (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))),
      ¬ ∃ x : APFB06.ByTheTie.Square.SqS, ∀ (isRow : Bool) (k : Fin 3),
        APFOne.TheSquare.foundOnLine isRow k
          ((turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))).1.1.2 p0 p0)
          (fun i => x (APFOne.TheSquare.lineCell isRow k i))) ∧
    ((Algebra.adjoin ℝ atAPlaceReadByMakings = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceReadByMakings, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧
      Amatᴴ = -Amat ∧ quarterMᴴ = quarterM ^ 3 ∧
      ∀ M ∈ Algebra.adjoin ℝ atAPlaceReadByMakings, Mᴴ ∈ Algebra.adjoin ℝ atAPlaceReadByMakings) ∧
    (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
    ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
      Amat = (-2 * I) • hOne 2 ∧
      firstM ((1 / 2 : ℂ) • hOne 2) = (1 / 4 : ℂ) • (quarterM * firstM Amat) ∧
      ((firstM ((1 / 2 : ℂ) • hOne 2))ᴴ = firstM ((1 / 2 : ℂ) • hOne 2) ∧
        firstM ((1 / 2 : ℂ) • hOne 2) * firstM ((1 / 2 : ℂ) • hOne 2) = firstM ((1 / 2 : ℂ) • hOne 2) ∧
        ¬ Commute (firstM ((1 / 2 : ℂ) • hOne 2)) (makingM true true)) ∧
      ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ atAPlaceReadByMakings) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) =
        (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M)) ∧
    fragmentsAtAPlace ⊆ Algebra.adjoin ℝ atAPlaceReadByMakings ∧
    (∀ (l : List APFOne.Mirror.OneStep) (s : Bool) (v : Num4),
      APFOne.Mirror.recordWeight l s (APFOne.Mirror.mirrorNum v) = APFOne.Mirror.recordWeight l s v) ∧
    (¬ ∃ κ : ℂ, cpart ⟨1, 0, -1, 0⟩ = κ • cpart ⟨1, 0, 1, 0⟩) ∧
    (∃ i j, recShare (toC (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)) i j ≠ recShare (toC (⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩)) i j) ∧
    (∀ v v' : Num4, weight v ≠ 0 → weight v' ≠ 0 →
      (∀ i, APFOne.Mirror.fourWeights v i * weight v' = APFOne.Mirror.fourWeights v' i * weight v) →
      ∃ κ : ℂ, cpart v' = κ • cpart v) :=
  ⟨the_quarter_turn_one_world_meets_every_declared_form_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
      C hC p0,
    fun _ x => a_state_is_reached_from_even_links_by_turns_exactly_when_every_loop_count_is_nought x,
    fun c turns =>
      after_any_turns_at_the_occupant_no_assignment_of_the_nine_readings_fits_every_family_read_from_its_tie
        p0 c turns,
    under_call_35_k2s_clauses_4_6_8_10_and_12_at_a_place_of_the_one_world,
    fun M _ => by rw [under_call_35_the_actions_each_read_by_a_making_generate_every_complex_map_of_the_joint]; trivial,
    APFOne.Mirror.at_even_links_no_word_of_ticks_and_makings_tells_a_number_from_its_mirror_at_the_origin,
    APFOne.Mirror.the_two_numbers_are_not_complex_multiples,
    APFOne.Mirror.in_the_ancestor_world_a_completed_context_tells_the_matching_joints_apart,
    APFOne.Mirror.with_one_link_of_count_one_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple⟩

end APFOne.Quarter
