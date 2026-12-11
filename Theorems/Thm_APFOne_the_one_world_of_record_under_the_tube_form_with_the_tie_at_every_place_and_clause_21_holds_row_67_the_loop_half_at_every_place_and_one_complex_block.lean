/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_world_of_record_under_the_tube_form_with_the_tie_at_every_place_and_clause_21_holds_row_67_the_loop_half_at_every_place_and_one_complex_block
title: The one theorem of record, restated after rows 68 and 69. The quarter-turn one world under the tube form holds row 67's theorem of record as it stands; clause 13's loop half through the tie at every place; and clause 21 by math, the quarter turn central with square minus one and the generated algebra one complex block, at every place and every two places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 17:58 Pacific: "You pick - proceed". Sib's matched reading of 18:06
 (row 67 holds) and her clause 21 file of 18:05 (row 69, matched by this seat). Row 67's file (pass 255), row 68's
 (pass 256) and row 69's, each used as it stands; their statements are restated here in their own words by this
 seat's script of pass 257.
status: Theorems about the SUPPLIED world of record under the tube form. Nothing is derived from the inputs. Parts 1
 to 11 and 13 rest on matched rows; part 12 (row 68) is compiled and not yet matched.
statement: in words.
 1 to 11. Row 67's theorem of record, as it stands: row 62's eight parts; the tie's loop half at the origin; clause
    14 and the integer counts for one way at every place; and R4, with K2's clause 7 (a), K4 and K5 at any two
    places.
 12. At every place, through the tie: one repeat turns two branches by turns of size squared 160 whose ratio is
    i z or its conjugate, up to a common sign; from six held, the other corner's record weight over the held
    corner's after j repeats is 5/9 (1 - Re (i z)^j); distinct numbers of repeats leave distinct ratios, which come
    near every value from nought to ten ninths.
 13. Clause 21 by math: at every place and every two places the quarter turn commutes with the generated algebra,
    whose commutant is the real span of one and the quarter turn, and which is the complex matrices of the joint;
    the quarter turn squares to minus one, and no map but nought anticommutes with it; and one way's words, through
    any links, commute with the quarter turn made at every place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, K3, K4 or K5, or any of their clauses, is discharged. Whether parts 9, 10 and 12
 meet clauses 13 and 14 as Paper 5 states them, and whether part 12 is Paper 5's effectiveness of clause 18's circle
 on the operational quotient, are the author's readings. The finite real C*-classification is neither imported nor
 needed here. Nothing here says a weight, a state, a share or a ratio is a probability. Nothing here is a gauge
 group or a field.
-/
import Theorems.Thm_APFOne_the_one_world_of_record_under_the_tube_form_with_the_tie_its_counts_and_two_places_holds_row_62_the_loop_half_through_the_tie_clause_14_and_R4
import Theorems.Thm_APFOne_at_every_place_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_z_so_two_record_weights_tell_every_two_numbers_of_repeats_apart
import Theorems.Thm_APFSib_clause_21_by_math_under_the_tube_form_the_actions_generate_every_complex_map_so_the_quarter_turn_is_central_and_the_algebra_is_one_complex_block_with_no_import_needed

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.Quarter

theorem the_one_world_of_record_under_the_tube_form_with_the_tie_at_every_place_and_clause_21
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    -- 1 to 11. row 67's theorem of record, as it stands
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid in
        -- 1 to 8. row 62's theorem of record, as it stands
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid in
        -- 1. everything pass 246's theorem of record holds, with the single link as its state at one place
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper1.Continuation Matrix Complex APFSib.Place APFOne.AtAPlace APFOne.WithTheLink in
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
    fragmentsAtAPlace ⊆ Algebra.adjoin ℝ atAPlaceWithTheLink) ∧
    -- 2. the tube form's loop counts
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.TubeForm in
    ∀ (k k' : Fin 3) (q : V3),     APFOne.Quarter.loopCount tubeFormLinks k k' q =
      if k = 0 ∧ k' = 1 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 then 1
      else if k = 1 ∧ k' = 0 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 then -1 else 0) ∧
    -- 3. every place reads as its class
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.TubeForm in
    ∀ (l : List APFOne.Mirror.OneStep) (s : Bool) (p : V3) (v : Num4),     recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) l) s p v = recordWeightAt tubeFormLinks l s (classOf p) v) ∧
    -- 4. from every place six ticks and a making tell the mirror pair apart
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.TubeForm in
    ∀ (p : V3),     ∃ s : Bool, recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s p ⟨1, 0, 1, 0⟩ = 0 ∧
      recordWeightAt tubeFormLinks APFOne.Mirror.sixTickList s p ⟨1, 0, -1, 0⟩ = 32) ∧
    -- 5. the builder's half of step 2: K2's clauses at every place, for one way and the joint
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm APFOne.TubeJoint in
    ∀ (p : V3),     -- the record weights at the place are those of the single link at the origin
    ((∀ (c : Fin 4) (v : Num4), oneWeightAt tubeFormLinks p c v = APFOne.Mirror.fourWeights v c) ∧
      ∀ (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2),
        jointWeightAt tubeFormLinks p c d J = APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J) ∧
    -- clause 4
    (Algebra.adjoin ℝ (atAPlaceTube p) = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceTube p, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    -- clause 6
    ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧ quarterMᴴ = quarterM ^ 3 ∧
      ∀ M ∈ Algebra.adjoin ℝ (atAPlaceTube p), Mᴴ ∈ Algebra.adjoin ℝ (atAPlaceTube p)) ∧
    -- clause 7 (a), for one way and for the joint
    ((∀ v v' : Num4, weight v ≠ 0 → weight v' ≠ 0 →
        (∀ i, oneWeightAt tubeFormLinks p i v * weight v' = oneWeightAt tubeFormLinks p i v' * weight v) →
        ∃ κ : ℂ, cpart v' = κ • cpart v) ∧
      ∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
        ((∀ c d, jointWeightAt tubeFormLinks p c d J * (jointWeightAt tubeFormLinks p 0 0 J' + jointWeightAt tubeFormLinks p 0 1 J' + jointWeightAt tubeFormLinks p 1 0 J' + jointWeightAt tubeFormLinks p 1 1 J') =
            jointWeightAt tubeFormLinks p c d J' * (jointWeightAt tubeFormLinks p 0 0 J + jointWeightAt tubeFormLinks p 0 1 J + jointWeightAt tubeFormLinks p 1 0 J + jointWeightAt tubeFormLinks p 1 1 J)) ↔
          ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    -- clause 8
    (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
    -- clause 10
    ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
      (∀ (c : Fin 4) (v : Num4), cpart (runThrough tubeFormLinks (wordsAt p c) (onlyAt p v) p) = ctxMatAt p c *ᵥ cpart v) ∧
      (∀ c : Fin 4, (ctxMatAt p c)ᴴ * sideM (ctxSideAt p c) * ctxMatAt p c =
        (APFOne.WithTheLink.ctxMat c)ᴴ * sideM (APFOne.WithTheLink.ctxSide c) * APFOne.WithTheLink.ctxMat c) ∧
      ((1 / 8 : ℂ) • ((partMat p)ᴴ * sideM true * partMat p) = (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat)ᴴ = (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) * ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) =
          (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ¬ Commute ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) (sideM true)) ∧
      ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ (atAPlaceTube p)) ∧
    -- clause 12
    (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) =
        (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M)) ∧
    -- 6. Sib's half of step 2: one way's loop word at every place; its circle is in the represented action
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.TubeLoops in
    ∀ (p : V3),     let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    -- the place's loop word multiplies the part with the axis at the place by 2 ± i and leaves nought elsewhere
    (∀ ψ : V3 → Num4, runThrough tubeFormLinks (wordAt p) ψ =
      onlyAt p (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p)))) ∧
    -- twice n times over, by five to the n times u to the n
    (∀ (n : ℕ) (v : Num4), runThrough tubeFormLinks (wordPowAt p (2 * n)) (onlyAt p (APFPaper6.MarkWorld.partOn true v)) =
        onlyAt p ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) ∧
      APFSib.Place.cpart ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
        (5 : ℂ) ^ n * u ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0) ∧
    -- clause 18: each count on the circle, some count nearer any turn than any fineness, distinct counts distinct
    (∀ n : ℕ, ‖u ^ n‖ = 1) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖u ^ n - exp (phi * I)‖ < eps) ∧
    (∀ n m : ℕ, u ^ n = u ^ m → n = m) ∧
    -- J: the quarter turn is in the real algebra of the place's loop word on the plane of the part
    APFSib.Holonomy.cmat I ∈ Algebra.adjoin ℝ {APFSib.Holonomy.cmat ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I)} ∧
    -- clauses 19 and 20: every turn's matrix commutes with the quarter turn and with every rotation
    (∀ w c : ℂ, APFSib.Holonomy.cmat w * APFSib.Holonomy.cmat I = APFSib.Holonomy.cmat I * APFSib.Holonomy.cmat w ∧
      APFSib.Holonomy.cmat w * APFSib.Holonomy.cmat c = APFSib.Holonomy.cmat c * APFSib.Holonomy.cmat w)) ∧
    -- 7. clause 13 by math: for one way that circle is a common phase that no record weight sees
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Complex APFSib.TubeLoops in
    ∀ (p : V3),     let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    (∀ n m : ℕ, u ^ n = u ^ m → n = m) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖u ^ n - exp (phi * I)‖ < eps) ∧
    (∀ (j : ℕ) (v : Num4) (l : List OneStep) (s : Bool) (q : V3),
      weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks (wordPowAt p j ++ l)
          (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
        5 ^ j * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
          (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)))) ∧
    -- 8. clause 13, the recombining half: a one-way word brings a place's two parts together, and the record
    --    weight is a fringe in their relative turn, at each class and at every place of the odd classes
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Complex APFSib.TubeLoops in
      (∀ (v : Num4),     recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 0, 0⟩ true]) true ⟨1, 0, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-4 + 3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re) ∧
      (∀ (v : Num4),     recordWeightAt tubeFormLinks (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 1, 0⟩ true]) true ⟨1, 1, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-4 - 3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re) ∧
      (∀ (v : Num4),     recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, -1, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 0, 0⟩ true]) true ⟨0, 0, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((5 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re) ∧
      (∀ (v : Num4),     recordWeightAt tubeFormLinks (APFSib.Holonomy.threeTicks ++ [.make ⟨1, 2, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 1, 0⟩ true]) true ⟨0, 1, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((-5 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re) ∧
      (∀ (p : V3) (_ : p.x % 2 = 1) (_ : p.y % 2 = 0) (v : Num4),     recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++
        APFSib.Holonomy.threeTicks ++ [.make ⟨1, 0, 0⟩ true])) true p v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) - 6 * (v.x * v.y - v.r * v.z)) ∧
      (∀ (p : V3) (_ : p.x % 2 = 1) (_ : p.y % 2 = 1) (v : Num4),     recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++ [.make ⟨0, 2, 1⟩ true] ++
        APFSib.Holonomy.threeTicks ++ [.make ⟨1, 1, 0⟩ true])) true p v =
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) + 6 * (v.x * v.y - v.r * v.z)))) ∧
    -- 9. clause 13's loop half through the tie, at the origin (row 64)
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place APFOne.TubeJoint APFOne.TieLoop in
        (∀ J : APFPaper6.TwoWays.Joint2,
        APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks
          tieFirstWord (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J))) =
          APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (tieRepeat J)) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC J (1, 0) = 0 → toC J (0, 0) = 0 → toC J (1, 1) = 0 →
        toC (tieRepeat J) (0, 1) = (-12 - 4 * I) * toC J (0, 1) ∧ toC (tieRepeat J) (1, 0) = 0 ∧
          toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, 6 * toC J (0, 1) = -(3 - I) * toC J (1, 0) → toC J (0, 0) = 0 →
        toC J (1, 1) = 0 →
        6 * toC (tieRepeat J) (0, 1) = 6 * ((12 - 4 * I) * toC J (0, 1)) ∧
          toC (tieRepeat J) (1, 0) = (12 - 4 * I) * toC J (1, 0) ∧
          toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0) ∧
      (Complex.normSq (-12 - 4 * I) = 160 ∧ Complex.normSq (12 - 4 * I) = 160 ∧
        (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I)) ∧
      (∀ j : ℕ, jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) =
          10 * Complex.normSq ((-12 - 4 * I) ^ j - (12 - 4 * I) ^ j) ∧
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) = 36 * 160 ^ j) ∧
      (∀ j : ℕ, jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) =
        5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
      (∀ j j' : ℕ, j ≠ j' →
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) *
            jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j'] heldSix) ≠
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j'] heldSix) *
            jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 10 / 9 → ∀ eps : ℝ, 0 < eps → ∃ j : ℕ,
        |jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) - t| < eps)) ∧
    -- 10. clause 14 and the integer counts for one way, at every place (row 65)
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm APFSib.TubeLoops APFSib.TubeUndo Complex in
      (∀ (p : V3) (ψ : V3 → Num4),     runThrough tubeFormLinks (undoAt p) ψ =
      onlyAt p (mulBy 2 (-turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p)))) ∧
      (∀ (p : V3) (ψ : V3 → Num4),     runThrough tubeFormLinks (wordAt p ++ undoAt p) ψ = onlyAt p (mulBy 5 0 (APFPaper6.MarkWorld.partOn true (ψ p))) ∧
      runThrough tubeFormLinks (undoAt p ++ wordAt p) ψ =
        onlyAt p (mulBy 5 0 (APFPaper6.MarkWorld.partOn true (ψ p)))) ∧
      (∀ (p : V3) (v : Num4) (l : List OneStep) (s : Bool) (q : V3),     weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks ((wordAt p ++ undoAt p) ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
      25 * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) ∧
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks ((undoAt p ++ wordAt p) ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
      25 * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q))) ∧
      (∀ (p : V3) (x y : ℂ),     ((starRingEnd ℂ) (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) * x) * y).re =
      ((starRingEnd ℂ) x * (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) * y)).re ∧
    ((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) = 5) ∧
      (∀ (p : V3) (m : ℤ),     let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ l : List OneStep, ∀ v : Num4,
      APFSib.Place.cpart (runThrough tubeFormLinks l (onlyAt p (APFPaper6.MarkWorld.partOn true v)) p) 0 =
        (5 : ℂ) ^ m.natAbs * u ^ m * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0)) ∧
    -- 11. R4: two ways at any two places, K2's clause 7 (a), K4 and K5 (row 66)
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm APFOne.TubeJoint APFOne.TwoPlaces in
    ∀ (p q : V3),     (∀ (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2), jointWeightAt2 tubeFormLinks p q c d J =
      APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J) ∧
    (∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
      ((∀ c d, jointWeightAt2 tubeFormLinks p q c d J * (jointWeightAt2 tubeFormLinks p q 0 0 J' +
          jointWeightAt2 tubeFormLinks p q 0 1 J' + jointWeightAt2 tubeFormLinks p q 1 0 J' +
          jointWeightAt2 tubeFormLinks p q 1 1 J') =
        jointWeightAt2 tubeFormLinks p q c d J' * (jointWeightAt2 tubeFormLinks p q 0 0 J +
          jointWeightAt2 tubeFormLinks p q 0 1 J + jointWeightAt2 tubeFormLinks p q 1 0 J +
          jointWeightAt2 tubeFormLinks p q 1 1 J)) ↔ ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    (Algebra.adjoin ℝ (atTwoPlaces p q) = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atTwoPlaces p q, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    ((∀ A B : Matrix (Fin 2) (Fin 2) ℂ, Commute (firstM A) (secondM B)) ∧ firstM 1 = 1 ∧ secondM 1 = 1 ∧
      (firstM (I • 1) = quarterM ∧ secondM (I • 1) = quarterM) ∧
      ∀ M : Matrix Ix Ix ℂ, M = ∑ i : Ix, ∑ j : Ix, firstM (single i.1 j.1 (M i j)) * secondM (single i.2 j.2 1)) ∧
    ((∀ c : Fin 4, toC (runSecond tubeFormLinks (wordsAt q 0) (runFirst tubeFormLinks (wordsAt p c)
        (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.choiJoint)) p q) =
          firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint ∧
        ∀ a b : Fin 2, (firstM (ctxMatAt p c) *ᵥ toC APFPaper6.TwoWays.choiJoint) (a, b) = ctxMatAt p c a b) ∧
      ∀ w : Bool, (makingM w true)ᴴ * makingM w true + (makingM w false)ᴴ * makingM w false = 1))) ∧
    -- 12. clause 13's loop half through the tie, at every place (row 68)
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place APFOne.TubeJoint APFOne.TieEvery in
    ∀ (p : V3),     (∀ J : APFPaper6.TwoWays.Joint2,
        APFPaper6.TwoWaysGrid.madePairF p false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks
          (tieWordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J))) =
          APFPaper6.TwoWaysGrid.onlyAtJ p p (tieRepeatAt p J)) ∧
      (∀ v : Num4, cpart (runThrough tubeFormLinks (tieWordAt p) (onlyAt p v) p) = tieMatAt p *ᵥ cpart v) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
        (p.x % 2 = 0 →
          toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0)) ∧
          toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (1, 0))) ∧
        (p.x % 2 = 1 →
          toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 + 4 * I) * toC J (0, 1)) ∧
          toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (0, 1) + (12 + 4 * I) * toC J (1, 0))) ∧
        toC (tieRepeatAt p J) (0, 0) = 0 ∧ toC (tieRepeatAt p J) (1, 1) = 0) ∧
      (Complex.normSq (tieSign p) = 1 ∧ Complex.normSq (-12 - 4 * I) = 160 ∧ Complex.normSq (12 - 4 * I) = 160 ∧
        (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I) ∧ Complex.normSq (-12 + 4 * I) = 160 ∧
        (12 + 4 * I : ℂ) = (starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I)) ∧
      (∀ j : ℕ,
        (p.x % 2 = 0 → jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
        (p.x % 2 = 1 → jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re))) ∧
      (∀ j j' : ℕ, j ≠ j' → jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j'] (heldSixAt p)) ≠ jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j'] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p))) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 10 / 9 → ∀ eps : ℝ, 0 < eps → ∃ j : ℕ,
        (p.x % 2 = 0 → |jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps) ∧
        (p.x % 2 = 1 → |jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps))) ∧
    -- 13. clause 21 by math: the quarter turn central, the algebra one complex block (row 69)
    (open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place APFSib.Clause21 in
        (∀ p : V3, (∀ M ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute quarterM M) ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p), Commute N M) →
        ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      Nonempty (Algebra.adjoin ℝ (APFOne.TubeJoint.atAPlaceTube p) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) ∧
    (∀ p q : V3, (∀ M ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute quarterM M) ∧
      (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q), Commute N M) →
        ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
      Nonempty (Algebra.adjoin ℝ (APFOne.TwoPlaces.atTwoPlaces p q) ≃ₐ[ℝ] Matrix Ix Ix ℂ)) ∧
    quarterM * quarterM = -1 ∧
    (∀ N : Matrix Ix Ix ℂ, N * quarterM = -(quarterM * N) → N = 0) ∧
    (∀ (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (ψ : V3 → Num4),
      APFOne.Mirror.runThrough L l (fun p => APFSib.Links.iTurn (ψ p)) =
        fun p => APFSib.Links.iTurn (APFOne.Mirror.runThrough L l ψ p))) :=
  ⟨the_one_world_of_record_under_the_tube_form_with_the_tie_its_counts_and_two_places C hC p0,
    APFOne.TieEvery.at_every_place_through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart,
    APFSib.Clause21.k3s_clause_21_by_math_under_the_tube_form⟩

end APFOne.Quarter
