/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_world_of_record_under_the_tube_form_holds_pass_246s_theorem_of_record_K2_at_every_place_and_one_ways_loop_word_whose_circle_no_record_weight_sees_and_its_fringe
title: Amendment C's step 3, restated after Sib's two clause 13 files. One theorem of record for the one world of record under the tube form: everything pass 246's theorem of record holds, with the single link as its state at one place; the tube form's loop counts; every place reads as its class; from every place six ticks and a making tell the mirror pair apart; at every place K2's clauses 4, 6, 7 (a), 8, 10 and 12 hold for one way and for the joint; at every place one way's loop word turns the part with the axis by 2 plus or minus i, so its repeats carry a circle in the represented action; that circle is a common phase that no record weight sees; and a one-way word brings a place's two parts together, its record weight a fringe in their relative turn, at each class and at every place of the odd classes
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 11:06 Pacific: "lets build a single one that holds all the rules";
 13:31: "yes, proceed as advised" (Amendment C, step 3); 15:28: "Ok, back to work"; 15:55: "Check sibs new drops".
 Sib's MSG_089 (15:36) and MSG_090 (15:49), asking that her rows be stated as the circle in the represented action,
 with the common orientation record-null and the relative orientation seen in recombination records. This file
 restates the master of pass 251 with that reading and with her two files of 15:33 and 15:48; the five parts it
 had are unchanged.
status: A conjunction of theorems on file, each restated here in the words of its own file. Every statement is about
 the SUPPLIED quarter-turn one world under the tube form, its supplied fragments, and the maps of a joint at a
 place. Nothing is derived from the inputs. Both ways are at the same place. Not typed here: a loop that turns one
 branch against another before they recombine (so clause 18's circle is not shown effective on the operational
 quotient), two ways at two places, clause 14, and the integer counts at the tube form.
statement: in words.
 1. Everything pass 246's theorem of record holds: the forms in every context, turns carrying every word, the one
    world at even links, the loop-count rule, the square after any turns, the mirror rule, and K2's clauses at a
    place at even links and at the single link.
 2. Under the tube form, the loop count is one on every square of the first two axes whose lower corner is even in
    both coordinates, minus one the other way round, and nought elsewhere.
 3. A word moved from a place's class to the place leaves there the weight it leaves at the class.
 4. From every place, six ticks and a making tell the mirror pair apart.
 5. At every place, for one way and for the joint, the record weights of the place's four contexts are the single
    link's at the origin, the context of six ticks closed on the side its class gives (with the axis where the first
    coordinate is odd, against it where it is even); and K2's clauses 4, 6, 7 (a), 8, 10 and 12 hold. Other words
    can tell places apart.
 6. At every place, one way's loop word acts on the part with the axis by 2 plus or minus i; twice n times over, by
    five to the n times the n-th count of the three-four-five turn or its conjugate. These counts are a circle in
    the represented action, to any fineness, with J in the real algebra of the word.
 7. At every place that circle is a common phase: its counts are distinct and come near every turn, yet the loop
    word repeated j times and then any list of steps leaves every record weight five to the j times what the list
    alone leaves, so no record weight sees the turn.
 8. A one-way word, the class's loop word without its first making, brings a place's two parts A and B together,
    and the record weight is 5(|A|² + |B|²) + 2 Re(c A conj B), with c = -4 + 3i, -4 - 3i, 5i and -5i at the classes
    (1, 0), (1, 1), (0, 0) and (0, 1); at every place of the classes (1, 0) and (1, 1) the moved word reads the same
    fringe.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2 or K3, or any of their clauses, is discharged. Nothing here says a weight, a
 state or a share is a probability. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFOne_the_one_world_of_record_at_one_link_of_count_one_holds_the_forms_turns_loops_the_square_the_mirror_rule_and_K2s_clauses_4_6_7a_8_10_and_12_at_a_place
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
import Theorems.Thm_APFSib_clause_13_the_recombining_half_under_the_tube_form_at_every_class_a_word_brings_a_places_two_parts_together_through_arms_of_equal_size_so_their_relative_turn_shows_as_a_full_fringe

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.Quarter

/-- Amendment C's step 3: the one world of record under the tube form, restated with Sib's clause 13 files. -/
theorem the_one_world_of_record_under_the_tube_form (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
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
      5 * weight v - 8 * (v.r * v.y + v.x * v.z) + 6 * (v.x * v.y - v.r * v.z))) :=
  ⟨the_one_world_of_record_at_one_link_of_count_one C hC p0,
    APFOne.TubeForm.tube_form_loop_count,
    APFOne.TubeForm.every_place_reads_as_its_class_under_the_tube_form,
    APFOne.TubeForm.from_every_place_under_the_tube_form_six_ticks_and_a_making_tell_the_mirror_pair_apart,
    APFOne.TubeJoint.under_the_tube_form_at_every_place_k2s_clauses_4_6_7a_8_10_and_12_for_one_way_and_the_joint,
    APFSib.TubeLoops.the_one_way_part_of_step_2_at_every_place_under_the_tube_form,
    APFSib.TubeLoops.at_every_place_the_loops_circle_is_a_common_phase_no_record_weight_sees,
    APFSib.TubeLoops.in_complex_numbers_the_class_one_nought_fringe_turns_on_i_times_three_plus_four_i,
    APFSib.TubeLoops.in_complex_numbers_the_class_one_one_fringe_turns_on_minus_i_times_three_minus_four_i,
    APFSib.TubeLoops.in_complex_numbers_the_class_nought_nought_fringe_turns_on_a_quarter_turn,
    APFSib.TubeLoops.in_complex_numbers_the_class_nought_one_fringe_turns_on_the_other_quarter_turn,
    APFSib.TubeLoops.at_every_place_of_the_class_one_nought_the_moved_word_reads_the_fringe,
    APFSib.TubeLoops.at_every_place_of_the_class_one_one_the_moved_word_reads_the_fringe⟩

end APFOne.Quarter
