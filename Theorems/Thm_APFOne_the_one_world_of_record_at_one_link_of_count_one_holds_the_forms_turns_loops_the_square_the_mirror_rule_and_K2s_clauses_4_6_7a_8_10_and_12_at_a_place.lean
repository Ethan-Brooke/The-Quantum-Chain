/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_world_of_record_at_one_link_of_count_one_holds_the_forms_turns_loops_the_square_the_mirror_rule_and_K2s_clauses_4_6_7a_8_10_and_12_at_a_place
title: The one world of record, read at a state with one link of count one. Everything pass 245's theorem of record holds; the mirror rule: where every loop count is nought or a half turn no word sees a number's mirror, and one link of count n around one square is seen exactly for n one or three; with one link of count one on each way, K2's clauses 4, 6, 7 (a), 8, 10 and 12 hold at a place, for one way and for the joint, from the world's own words; and the world of two ways at a place lies inside the one world's algebra there at that link
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 12:06 Pacific: "Does the fix match physics? If so implement and
 proceed"; 11:06: "lets build a single one that holds all the rules". Pass 245's theorem of record; this pass's
 mirror rule and its clauses at a place with the link.
status: Every statement is about the SUPPLIED quarter-turn one world, its supplied fragments, and the maps of a
 joint at a place. Nothing is derived from the inputs. The clauses at a place are at the origin; at even links
 clause 7 (a) fails, and at one link of count one on each way it holds for one way and for the joint. Other places,
 other links, and K2 as a whole are not typed here.
statement: in words.
 1. Everything pass 245's theorem of record holds: the forms in every context, turns carrying every word, the one
    world at even links, the loop-count rule, the square after any turns, K2's clauses 4, 6, 8, 10 and 12 at a
    place at even links, the world of two ways at a place inside the algebra there, the mirror unseen at even
    links, and clause 7 (a) for one way with the link.
 2. Where every loop count of a way's links is nought or a half turn, no word through those links tells a number
    from its mirror at the origin.
 3. With one link of count n around one square, the mirror is unseen for n nought or two, and six ticks and a
    making see it for n one or three.
 4. With one link of count one on each way, K2's clauses 4, 6, 7 (a), 8, 10 and 12 hold at a place, for one way and
    for the joint, from the world's own words.
 5. Every fragment of the world of two ways at a place acts by a map in the one world's algebra at a place with the
    link.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight, a state or
 a share is a probability.
-/
import Theorems.Thm_APFOne_the_one_world_of_record_the_quarter_turn_one_world_holds_the_forms_turns_loops_the_square_K2_at_a_place_and_clause_7a_where_a_loop_count_is_not_nought
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
import Theorems.Thm_APFOne_with_one_link_of_count_one_K2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world_for_one_way_and_the_joint_from_the_worlds_own_words

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper1.Continuation Matrix Complex APFSib.Place APFOne.AtAPlace
  APFOne.WithTheLink

namespace APFOne.Quarter

/-- 1 to 5. The one world of record, read at a state with one link of count one. -/
theorem the_one_world_of_record_at_one_link_of_count_one (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    ( (SevenHoldQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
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
       ∃ κ : ℂ, cpart v' = κ • cpart v)) ∧
    (∀ L : LinksQ, (∀ k k' q, loopCount L k k' q = 0 ∨ loopCount L k k' q = 2) →
      ∀ (l : List APFOne.Mirror.OneStep) (s : Bool) (v : Num4),
        APFOne.Mirror.recordWeightThrough L l s (APFOne.Mirror.mirrorNum v) =
          APFOne.Mirror.recordWeightThrough L l s v) ∧
    (∀ n : ZMod 4, loopCount (witnessLinks n) 1 0 ⟨0, 0, 0⟩ = n ∧
      ((n = 0 ∨ n = 2) → ∀ (l : List APFOne.Mirror.OneStep) (s : Bool) (v : Num4),
        APFOne.Mirror.recordWeightThrough (witnessLinks n) l s (APFOne.Mirror.mirrorNum v) =
          APFOne.Mirror.recordWeightThrough (witnessLinks n) l s v) ∧
      ((n = 1 ∨ n = 3) →
        APFOne.Mirror.recordWeightThrough (witnessLinks n) APFOne.Mirror.sixTickList true ⟨1, 0, 1, 0⟩ ≠
          APFOne.Mirror.recordWeightThrough (witnessLinks n) APFOne.Mirror.sixTickList true ⟨1, 0, -1, 0⟩)) ∧
    ( (Algebra.adjoin ℝ atAPlaceWithTheLink = ⊤ ∧
       ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceWithTheLink, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
     ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧
       Pmatᴴ = Pmat ∧ ((1 / 4 : ℂ) • Fmat)ᴴ * ((1 / 4 : ℂ) • Fmat) = 1 ∧ quarterMᴴ = quarterM ^ 3 ∧
       ∀ M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink, Mᴴ ∈ Algebra.adjoin ℝ atAPlaceWithTheLink) ∧
     ((∀ v v' : Num4, weight v ≠ 0 → weight v' ≠ 0 →
         (∀ i, APFOne.Mirror.fourWeights v i * weight v' = APFOne.Mirror.fourWeights v' i * weight v) →
         ∃ κ : ℂ, cpart v' = κ • cpart v) ∧
       ∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
         ((∀ c d, jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J *
             (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J' +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J' +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J' +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J') =
           jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J' *
             (jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 0 J +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 0 1 J +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 0 J +
               jointRecordWeight (APFOne.Quarter.witnessLinks 1) 1 1 J)) ↔
           ∃ κ : ℂ, toC J' = κ • toC J)) ∧
     (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
     ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
       (∀ v : Num4, cpart (APFOne.Mirror.partwayThrough (APFOne.Quarter.witnessLinks 1) (onlyAt ⟨0, 0, 0⟩ v)
         ⟨0, 0, 0⟩) = Pmat *ᵥ cpart v) ∧
       ((firstM ((1 / 4 : ℂ) • Pmat))ᴴ = firstM ((1 / 4 : ℂ) • Pmat) ∧
         firstM ((1 / 4 : ℂ) • Pmat) * firstM ((1 / 4 : ℂ) • Pmat) = firstM ((1 / 4 : ℂ) • Pmat) ∧
         ¬ Commute (firstM ((1 / 4 : ℂ) • Pmat)) (makingM true true)) ∧
       ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ atAPlaceWithTheLink) ∧
     (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
       ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
       (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
       (∀ w s : Bool, ω (makingM w s) =
         (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
       ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M)) ∧
    fragmentsAtAPlace ⊆ Algebra.adjoin ℝ atAPlaceWithTheLink :=
  ⟨the_one_world_of_record C hC p0,
    APFOne.Mirror.where_every_loop_count_is_nought_or_a_half_turn_no_word_tells_a_number_from_its_mirror,
    APFOne.Mirror.one_link_of_count_n_around_one_square_sees_the_mirror_exactly_when_n_is_one_or_three,
    with_one_link_of_count_one_k2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world,
    fun M _ => by
      rw [with_one_link_of_count_one_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint]
      trivial⟩

end APFOne.Quarter
