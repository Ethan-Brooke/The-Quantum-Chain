/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_K1_on_held_rings_from_B06_sentence_by_sentence_using_only_its_fifth_seventh_and_eighth_sentences
title: K1 on held rings from B06, sentence by sentence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: PROVED (standard axioms), of the hypotheses named in the note. Research, not certified.
statement: in words. The statement of K1_on_held_rings_from_B06s_proposed_form (the row of pass 865), with B06 taken
 sentence by sentence in place of the form certified on 27 November. The proof uses sentences 5, 7 and 8 and no other, so
 no reading of the last sentence bears on it.
note: What it rests on, as there: that the outputs are tested distinctions of the context, each drawn by some process, and
 that the holds keep K1's table with signs (records 110, 144, 168, 193), which is ruled and not derived here.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept
import Theorems.Thm_APFBuilder_K1_on_held_rings_from_B06s_proposed_form_where_the_holds_keep_K1s_table_it_is_a_positive_multiple_of_the_occupants_score_and_meets_K1s_typed_hypotheses

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1sTableOfOwnRecords APFSib.K2Readout
  APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach Matrix

open APFBuilder.K1OnHeldRings APFPaper1.Continuation APFPaper1.Source

variable {n : ℕ}
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **K1 on held rings, from B06 as worded.** The statement of `K1_on_held_rings_from_B06s_proposed_form`, with B06 taken
sentence by sentence. Its proof uses sentences 5, 7 and 8 and no other. -/
theorem K1_on_held_rings_from_B06
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (hB06 : B06 step resource calibration C D protocols J actualJoint keptFrag
      sufficient usesToRealize tested epsilon)
    (g : Context) [DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (out : Fin n × Bool → Task (Cont step resource calibration C g) (D g)) (hd : ∀ o, tested g (out o))
    (drawn : ∀ o, ∃ q : {p // p ∈ protocols g}, SourceServes
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) q {out o}) :
    let M : {p // p ∈ protocols g} → Set (Record g) := fun q => ↑(keptByFragments keptFrag g q.val.2)
    ∃ K : Finset (Record g), (∀ o, sourceNeeds M (sufficient g) (usesToRealize g) {out o} ⊆ ↑K) ∧
      (∀ a ∈ K, ∃ o q, SourceServes M (sufficient g) (usesToRealize g) q {out o} ∧ a ∈ M q) ∧
      ∀ mark : Fin n × Bool → ↥K → Bool, (mark = aloneMark M (sufficient g) (usesToRealize g) out K ∨
          mark = partyMark (outKeeps M (sufficient g) (usesToRealize g) out K)) →
        HoldsKeep (atomTable (fun _ : ↥K => epsilon g) mark) →
        ∃ k : ℕ, 1 ≤ k ∧
          let F := recordForm (fun _ : ↥K => epsilon g) mark
          (∀ e p : Fin n → ℂ, F e p = epsilon g * k * score e p) ∧ IsBilinear F ∧ IsNondegenerate F ∧
            FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
            (∀ r, Linearizes (fun v w => epsilon g * k * wordScore r v w) (runClass r) (runClass r) F) ∧
            ∀ (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)), (∀ w, θ (runClass r w) = runClass r w) →
              θ = LinearEquiv.refl ℝ (Fin n → ℂ) := by
  intro M
  classical
  obtain ⟨⟨-, h5, -, h7, h8⟩, -⟩ := hB06
  have one := h5 g
  have hpos := (h7 g).1
  obtain ⟨q₀, none⟩ := h8 g
  choose q hq using drawn
  refine ⟨Finset.univ.biUnion fun o => keptByFragments keptFrag g (q o).val.2, fun o a ha => ?_, fun a ha => ?_,
    fun mark hm hH => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, ha (q o) (hq o)⟩)
  · obtain ⟨o, _, h⟩ := Finset.mem_biUnion.1 ha
    exact ⟨o, q o, hq o, h⟩
  · have hK : ∀ o, sourceNeeds M (sufficient g) (usesToRealize g) {out o} ⊆
        ↑(Finset.univ.biUnion fun o => keptByFragments keptFrag g (q o).val.2) := fun o a ha =>
      Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ o, ha (q o) (hq o)⟩)
    rcases hm with rfl | rfl
    · obtain ⟨k, hk, form, h1, h2, h3, h4⟩ :=
        K1_on_held_rings_from_the_records_each_output_needs_alone one none out hd _ hK (epsilon g) hpos hH
      exact ⟨k, hk, form, h1, h2, h3, h4, fun r θ h => the_boundary_role_exchange_is_the_identity r θ h⟩
    · obtain ⟨k, hk, form, h1, h2, h3, h4⟩ :=
        K1_on_held_rings_from_the_records one none out hd _ hK (epsilon g) hpos hH
      exact ⟨k, hk, form, h1, h2, h3, h4, fun r θ h => the_boundary_role_exchange_is_the_identity r θ h⟩

end APFB06.SentenceBySentence
