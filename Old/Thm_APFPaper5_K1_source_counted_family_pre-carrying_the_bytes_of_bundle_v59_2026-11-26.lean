/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not built in the ledger repo, not built on the build machine)
name: APFPaper5_K1_source_counted_family
title: On any source data of the declared forms and for any cost of records that is never negative, the table of scores of a counted family is bilinear with a faithful nonnegative diagonal
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 11:20 HST: "Yes", in answer to this seat's "Shall I make the cut?"
 (RULING_make_the_cut_for_K1_on_the_spine_2026-11-16). Before it, 10:59 HST: "Yes" to K1 on the spine with
 its score and "counted" as definition nodes
 (RULING_K1_goes_on_the_spine_with_its_score_and_counted_as_definition_nodes_2026-11-16).
 MOVED, NOT NEW. The four theorems below were typed on 2026-11-15 in Thm_APFPaper5_K1_on_source_data
 (pre-cut sha256 6ca5d9b66c50938e503e99cb664a99b1add8b80f418492260dbb096c787f5371, kept in Old/). Their
 statements and proofs are unchanged, character for character. They were moved so that the K1 node on the
 foundation's own data no longer imports the record ledger, the least bill or a supplied pair.
 The score is the author's ruling B (2026-11-14 22:13 HST) with "party to" (2026-11-15 05:07 HST).
 "Counted" is his call 2 (2026-11-14 19:57 HST) with ruling A (2026-11-15 06:17 HST). Both as typed in
 Def_APFPaper5_K1_SourcePartyScore. RULING_ledger_item_by_item_and_the_goal_2026-11-15 (the K layer on
 the foundation's own data).
standing: THEOREMS ON DEFINITIONS, on the data the declared forms are stated over.
consumes_inputs: none. No declared input is used as a hypothesis and none is proved. The statement holds
 by what the score and "counted" mean.
theorems:
 - (sourceNeeds_mono) a larger family needs at least what a smaller one needs.
 - (source_own_record_of_alone_not_rest) a record that a distinction needs when held alone and that the
   others together do not need: that distinction is party to it and no other is.
 - (source_party_score_meets_K1) K1's typed conditions from the own-record clause, for any cost of records
   that is never negative. No law on a bill is used.
 - (source_counted_family_meets_K1) the same for a counted family.
for the reader:
 - ONE CLAUSE DOES THE WORK. source_counted_family_meets_K1 uses the own-record clause of "counted" and
   nothing else. Within capacity, tested and support-novel are in the definition and are not used here.
 - The own-record clause is stronger than K1 needs. The exact condition is partyScore_faithful_iff, in
   Thm_APFPaper5_K1_ledger_party_score.
 - Finitely many records is a typing hypothesis ([Fintype Record]).
not claimed:
 - That any family is counted. Nothing here derives "counted" from the declared inputs. On a record ledger
   with the availability sentence the declared B05 gives it (counted_of_available). On a record ledger
   with a joint record it can fail with B05 holding (Thm_APFPaper5_K1_free_pair_paid_relation).
 - What a record costs. That Paper 5's obligation K1 is discharged. Anything about orientation, a hold, a
   turn or K3.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_SourcePartyScore
import Theorems.Thm_APFPaper5_K1_party_score_of_own_record

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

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

/-- K1's typed conditions for the ruled score of a counted family, on any source data of the declared
forms and for any cost of records that is never negative. -/
theorem source_counted_family_meets_K1 (w : Record → ℝ) (hw : ∀ a, 0 ≤ w a)
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop) (C : ℝ) (dist : ι → D)
    (h : SourceCounted w wholeResource calibration maintained sufficient usesToRealize tested C
      dist) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist)) ∧
      FaithfulNonnegDiagonal
        (tableForm (sourcePartyScore w maintained sufficient usesToRealize dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) :=
  source_party_score_meets_K1 w hw maintained sufficient usesToRealize dist h.2

end Source

end APFPaper5.K1
