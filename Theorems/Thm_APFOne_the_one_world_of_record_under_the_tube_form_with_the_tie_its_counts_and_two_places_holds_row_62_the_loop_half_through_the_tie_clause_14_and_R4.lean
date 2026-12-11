/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_world_of_record_under_the_tube_form_with_the_tie_its_counts_and_two_places_holds_row_62_the_loop_half_through_the_tie_clause_14_and_R4
title: The one theorem of record, restated after rows 64 to 66. The quarter-turn one world under the tube form holds row 62's theorem of record as it stands; clause 13's loop half through the tie at the origin, where the three-four-five turn times a quarter turn reaches two record weights as a relative turn and distinct counts are told apart; clause 14 and the integer counts for one way at every place; and R4, with K2's clause 7 (a), K4 and K5 at any two places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 17:58 Pacific: "You pick - proceed", after this seat's question of
 which work comes next. Sib's matched reading of 17:44 (rows 64 and 66 hold) and her MSG_101, which leaves to this
 seat how the theorem of record words clause 18 after row 64. Row 62's file (pass 252), row 64's (pass 253), Sib's
 row 65 file (clause 14 at the tube form) and row 66's (pass 254), each used as it stands; their statements are
 restated here in their own words by this seat's script of pass 255.
status: Theorems about the SUPPLIED world of record under the tube form. Nothing is derived from the inputs. Every
 part is a theorem of a file already matched by the seat that did not write it. Row 63 (the fringe reads the loop
 count, with patterns that are not the tube form) stays beside the theorem of record, not in it.
statement: in words.
 1 to 8. Row 62's theorem of record, as it stands: pass 246's theorem of record with the single link as its state
    at one place; the tube form's loop counts; every place read as its class; six ticks and a making telling the
    mirror pair apart from every place; K2's clauses 4, 6, 7 (a), 8, 10 and 12 at every place for one way and the
    joint; one way's loop word at every place, its circle in the represented action; that circle a common phase
    for one way, which no record weight sees; and the recombining half of clause 13 at each class.
 9. Through the tie, at the origin: one repeat of the joint word turns its two branches by -12 - 4i and 12 - 4i,
    of one size, the second the first times i z; from six held, two record weights after j repeats stand in the
    ratio 5/9 (1 - Re (i z)^j); distinct numbers of repeats leave them in distinct ratios; and the ratio comes
    near every value from nought to ten ninths. So in the joint the counts of the three-four-five turn, times a
    quarter turn, are told apart by record weights, where for one way (part 7) they are not.
 10. Clause 14 and the integer counts, one way, at every place: an undoing word multiplies the part with the axis
    by the conjugate of the loop word's number; loop and undo, in either order, multiply it by five, and leave
    every record weight 25 times what any following list leaves alone; the two numbers are adjoint for
    Re(conj x y); and for every whole number m some word multiplies the part by five to the size of m times u to
    the m.
 11. R4: with the first way at any p and the second at any q, the sixteen record weights are the single link's
    at the origin and tell held joints apart up to a complex multiple; the actions there generate every complex
    map of the joint; and K4's and K5's clauses hold there.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, K3, K4 or K5, or any of their clauses, is discharged. Whether part 9 is
 Paper 5's effectiveness of clause 18's circle on the operational quotient, and whether parts 9 and 10 meet
 clauses 13 and 14 as Paper 5 states them, are the author's readings. Nothing here says a weight, a state, a share
 or a ratio is a probability. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFOne_the_one_world_of_record_under_the_tube_form_holds_pass_246s_theorem_of_record_K2_at_every_place_and_one_ways_loop_word_whose_circle_no_record_weight_sees_and_its_fringe
import Theorems.Thm_APFOne_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_times_the_three_four_five_turn_so_two_record_weights_tell_every_two_numbers_of_repeats_apart
import Theorems.Thm_APFSib_clause_14_under_the_tube_form_at_every_place_an_undoing_word_turns_by_the_conjugate_so_with_the_loop_word_it_makes_five_in_either_order_and_every_integer_count_is_a_word
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.Quarter

theorem the_one_world_of_record_under_the_tube_form_with_the_tie_its_counts_and_two_places
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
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
      ∀ w : Bool, (makingM w true)ᴴ * makingM w true + (makingM w false)ᴴ * makingM w false = 1)) :=
  ⟨the_one_world_of_record_under_the_tube_form C hC p0,
    APFOne.TieLoop.through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart,
    ⟨APFSib.TubeUndo.at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i,
      APFSib.TubeUndo.at_every_place_the_loop_word_and_its_undoing_word_make_five_in_either_order,
      APFSib.TubeUndo.after_the_loop_word_and_its_undoing_word_any_list_leaves_twenty_five_times_every_record_weight,
      APFSib.TubeUndo.the_undoing_number_is_the_adjoint_of_the_loop_number,
      APFSib.TubeUndo.at_every_place_every_integer_count_of_the_turn_is_a_word⟩,
    APFOne.TwoPlaces.under_the_tube_form_at_every_two_places_k2s_clause_7a_and_k4_and_k5_for_the_joint⟩

end APFOne.Quarter
