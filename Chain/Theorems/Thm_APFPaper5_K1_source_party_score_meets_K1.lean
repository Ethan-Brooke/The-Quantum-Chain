/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-22; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_source_party_score_meets_K1
title: On any source data of the declared forms and for any cost of records that is never negative, the table of scores of a family each of whose members has a paid record of its own is bilinear with a faithful nonnegative diagonal
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-22 10:36 HST: "Yes", in answer to this seat's "Shall I restate K1 that way, with
 `markClass` in its own file, and build bundle v59, yes or no?"
 (RULING_restate_K1_on_the_own_record_clause_with_markClass_in_its_own_file_and_build_bundle_v59_2026-11-22).
 Before it, 09:27 HST, to the builder seat: "k1 may NOT rest on a node that isnt live, k1 definition stands
 alone, I sign": that seat's record,
 RULING_K1_may_not_rest_on_a_node_that_is_not_LIVE_the_K1_definition_stands_alone_and_the_author_signs_2026-11-22.
 MOVED, NOT NEW. The three theorems below were typed on 2026-11-15 in Thm_APFPaper5_K1_on_source_data and moved
 on 2026-11-16 to Thm_APFPaper5_K1_source_counted_family (the file of bundle v58, sha256
 a54bc6a4c0ffff489bbdf385f36b11c79ebc0dee8a5839524d5ad78b27d4d49c, kept as
 Old/Thm_APFPaper5_K1_source_counted_family_pre-restating_v59_2026-11-22.lean). Their statements and proofs are
 unchanged, character for character: the text is cut from that file by position (Notes/bodies_v59.py.txt). Each
 compiles to the same statement as in bundle v58, compared by script
 (Notes/signatures_of_the_declarations_of_the_three_files_in_v58.txt and
 Notes/signatures_of_the_declarations_of_the_eight_files_in_v59.txt). They were moved so that they rest on no
 earlier node: this file imports Def_APFPaper5_K1_SourceScoreAndOwnRecord and
 Thm_APFPaper5_K1_party_score_of_own_record, and nothing under them names the family cost or a declared input.
 The score is the author's ruling B (2026-11-14 22:13 HST) with "party to" (2026-11-15 05:07 HST). The
 own-record clause is his ruling A (2026-11-15 06:17 HST), which made it part of what "counted" means.
 Paper 5 Supplement v7.33:3038-3041 (K1), read again on 2026-11-22: it asks for one completed ordered score, the
 typed boundary-role linear isomorphism and a faithful nonnegative diagonal. It names no condition on a family;
 the conditions here are the author's rulings.
standing: THEOREMS ON DEFINITIONS, on the data the declared forms are stated over.
consumes_inputs: none. No declared input is used as a hypothesis and none is proved. The statement holds by what
 the score and the own-record clause mean.
theorems:
 - (sourceNeeds_mono) a larger family needs at least what a smaller one needs.
 - (source_own_record_of_alone_not_rest) a record that a distinction needs when held alone and that the others
   together do not need: that distinction is party to it and no other is.
 - (source_party_score_meets_K1) K1's typed conditions from the own-record clause, for any cost of records that
   is never negative. No law on a bill is used.
for the reader:
 - The own-record clause is stronger than K1 needs. The exact condition is partyScore_faithful_iff, in
   Thm_APFPaper5_K1_ledger_party_score. This is carried over from the header of the file these came from.
 - Finitely many records is a typing hypothesis ([Fintype Record]).
not claimed:
 - That any family has the own-record clause, or is counted. Nothing here derives either from the declared
   inputs.
 - What a record costs. That Paper 5's obligation K1 is discharged. Anything about orientation, a hold, a turn
   or K3.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
   derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_SourceScoreAndOwnRecord
import Theorems.Thm_APFPaper5_K1_party_score_of_own_record

set_option autoImplicit false

namespace APFPaper5.K1

/-! ### On any source data of the declared forms -/

section Source

variable {D P R Record : Type*}

/-- A larger family needs at least what a smaller one needs. -/
theorem sourceNeeds_mono (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) {S T : Finset D} (h : S ⊆ T) :
    sourceNeeds maintained sufficient usesToRealize S ⊆
      sourceNeeds maintained sufficient usesToRealize T := by
  intro a ha p hp
  exact ha p (fun d hd => hp d (h hd))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]

/-- A record that a distinction needs when held alone and that the others together do not need: that
distinction is party to it and no other is. -/
theorem source_own_record_of_alone_not_rest (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (i : ι) (a : Record)
    (halone : a ∈ sourceNeeds maintained sufficient usesToRealize {dist i})
    (hrest : a ∉ sourceNeeds maintained sufficient usesToRealize ((Finset.univ.erase i).image dist)) :
    PartyTo (sourceKeeps maintained sufficient usesToRealize dist) i a ∧
      ∀ j, PartyTo (sourceKeeps maintained sufficient usesToRealize dist) j a → j = i := by
  constructor
  · refine ⟨∅, ?_, ?_⟩
    · unfold sourceKeeps
      apply @decide_eq_true _ (Classical.propDecidable _)
      have h : (insert i (∅ : Finset ι)).image dist = {dist i} := by simp
      rw [h]
      exact halone
    · unfold sourceKeeps
      apply @decide_eq_false _ (Classical.propDecidable _)
      intro h
      exact hrest (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.image_subset_image (Finset.empty_subset _)) h)
  · rintro j ⟨S, h1, h2⟩
    unfold sourceKeeps at h1 h2
    have h1' : a ∈ sourceNeeds maintained sufficient usesToRealize ((insert j S).image dist) :=
      @of_decide_eq_true _ (Classical.propDecidable _) h1
    have h2' : a ∉ sourceNeeds maintained sufficient usesToRealize (S.image dist) :=
      @of_decide_eq_false _ (Classical.propDecidable _) h2
    by_contra hji
    by_cases hiS : i ∈ S
    · exact h2' (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem dist hiS)) halone)
    · have hsub : insert j S ⊆ Finset.univ.erase i := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · exact Finset.mem_erase.mpr ⟨by rw [h]; exact hji, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hiS (e ▸ h), Finset.mem_univ _⟩
      exact hrest (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.image_subset_image hsub) h1')

variable [Fintype Record]

/-- K1's typed conditions on source data, for any cost of records that is never negative, from the
own-record clause. No law on a bill is used. -/
theorem source_party_score_meets_K1 (w : Record → ℝ) (hw : ∀ a, 0 ≤ w a)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (dist : ι → D)
    (hown : SourceHasOwnPaidRecord w maintained sufficient usesToRealize dist) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist)) ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) := by
  have h : sourcePartyScore w maintained sufficient usesToRealize dist =
      partyScore w (sourceKeeps maintained sufficient usesToRealize dist) := rfl
  rw [h]
  apply partyScore_meets_K1_of_own_record w hw
  intro i
  obtain ⟨a, hpos, h1, h2⟩ := hown i
  have hp := source_own_record_of_alone_not_rest maintained sufficient usesToRealize dist i a h1 h2
  exact ⟨a, hpos, hp.1, hp.2⟩

end Source

end APFPaper5.K1
