/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
title: The typings of the reduced B06's record sentences do not depend on how the distinctions are named: serving, what a family needs, drawing exactly, one record each, every record drawn, and every part drawn alone are carried along a one-to-one renaming of the distinctions
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 45999a135225f52ffa63bb7ac75bf95363b90560849df39c489bc119185c1b65), kept in Old/ as
 Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions_pre-restating_v189_2026-11-21.lean.
 No declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not
 reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 7 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper1_DrawingIsKeeping, Def_APFPaper1_OneRecordEach
 and Def_APFPaper1_DrawsExactly, and its Def_APFPaper5_K1_SourcePartyScore (SourceServes, sourceNeeds),
 in this tree with their bytes unchanged; their definitions were read in full. Def_APFB06_PhysicalDomain
 (taskEquiv), which is why this is wanted: a world's distinctions reach B06's declared form through a
 renaming as B06 tasks.
status: PROVED. General: no world, no input, no named hypothesis. It is about the pull-back seat's
 typings, which are proposals and not declared forms.
consumes_inputs: none.
statement:
 - (serving_is_carried_along_a_renaming, what_a_family_needs_is_carried_along_a_renaming) for two
   families that the renaming matches member for member.
 - (drawing_exactly_is_carried_along_a_renaming, one_record_each_is_carried_along_a_renaming,
   every_record_drawn_is_carried_along_a_renaming, every_part_drawn_alone_is_carried_along_a_renaming)
   the four typings, from the distinctions as named to the distinctions as renamed.
not claimed: the converse directions, which are not needed here and not typed; anything about the bill
 (it does not mention distinctions); that the typings are faithful to the sentences. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper1_DrawsExactly
import Mathlib.Data.Finset.Image

set_option autoImplicit false

namespace APFB06

section

variable {T D P Record : Type*} (e : T ≃ D)
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
variable (usesToRealize : P → D → Set Record → Prop)

/-- A protocol serves a family of renamed distinctions exactly when it serves the family they name. -/
theorem serving_is_carried_along_a_renaming (p : P) (ST : Finset T) (SD : Finset D)
    (hS : ∀ t, t ∈ ST ↔ e t ∈ SD) :
    APFPaper5.K1.SourceServes maintained (fun q s t => sufficient q s (e t))
        (fun q t s => usesToRealize q (e t) s) p ST ↔
      APFPaper5.K1.SourceServes maintained sufficient usesToRealize p SD := by
  constructor
  · intro h d hd
    have ht : e.symm d ∈ ST := by
      apply (hS (e.symm d)).mpr
      rw [Equiv.apply_symm_apply]
      exact hd
    obtain ⟨sigma, h1, h2, h3⟩ := h (e.symm d) ht
    have h2' : sufficient p sigma (e (e.symm d)) := h2
    have h3' : usesToRealize p (e (e.symm d)) sigma := h3
    rw [Equiv.apply_symm_apply] at h2' h3'
    exact ⟨sigma, h1, h2', h3'⟩
  · intro h t ht
    exact h (e t) ((hS t).mp ht)

/-- The records a family of renamed distinctions needs are the records the family they name needs. -/
theorem what_a_family_needs_is_carried_along_a_renaming (ST : Finset T) (SD : Finset D)
    (hS : ∀ t, t ∈ ST ↔ e t ∈ SD) :
    APFPaper5.K1.sourceNeeds maintained (fun q s t => sufficient q s (e t))
        (fun q t s => usesToRealize q (e t) s) ST =
      APFPaper5.K1.sourceNeeds maintained sufficient usesToRealize SD := by
  ext a
  constructor
  · intro h
    show ∀ q : P, APFPaper5.K1.SourceServes maintained sufficient usesToRealize q SD →
      a ∈ maintained q
    intro q hq
    exact h q ((serving_is_carried_along_a_renaming e maintained sufficient usesToRealize q ST SD
      hS).mpr hq)
  · intro h
    show ∀ q : P, APFPaper5.K1.SourceServes maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) q ST → a ∈ maintained q
    intro q hq
    exact h q ((serving_is_carried_along_a_renaming e maintained sufficient usesToRealize q ST SD
      hS).mp hq)

/-- A protocol that draws exactly a family draws exactly the family of its renamed distinctions. -/
theorem drawing_exactly_is_carried_along_a_renaming (tested : D → Prop) (p : P) (ST : Finset T)
    (SD : Finset D) (hS : ∀ t, t ∈ ST ↔ e t ∈ SD)
    (h : APFPaper1.Source.DrawsExactly maintained sufficient usesToRealize tested p SD) :
    APFPaper1.Source.DrawsExactly maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) p ST := by
  refine ⟨(serving_is_carried_along_a_renaming e maintained sufficient usesToRealize p ST SD
    hS).mpr h.1, ?_⟩
  intro t htest hdraw
  exact (hS t).mpr (h.2 (e t) htest hdraw)

/-- One record each, of the distinctions as renamed. -/
theorem one_record_each_is_carried_along_a_renaming
    (h : APFPaper1.Source.OneRecordEach maintained sufficient usesToRealize) :
    APFPaper1.Source.OneRecordEach maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) := by
  obtain ⟨recordOf, hrec⟩ := h
  exact ⟨fun t => recordOf (e t), fun p t => hrec p (e t)⟩

/-- Every record a protocol keeps is drawn, of the distinctions as renamed. -/
theorem every_record_drawn_is_carried_along_a_renaming (tested : D → Prop)
    (h : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested) :
    APFPaper1.Source.EveryRecordIsDrawn maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) := by
  intro p r hr
  obtain ⟨SD, hne, htest, hserves, hneeds⟩ := h p r hr
  have hS : ∀ t, t ∈ SD.map e.symm.toEmbedding ↔ e t ∈ SD := by
    intro t
    constructor
    · intro ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
      show e (e.symm d) ∈ SD
      rw [Equiv.apply_symm_apply]
      exact hd
    · intro ht
      exact Finset.mem_map.mpr ⟨e t, ht, Equiv.symm_apply_apply e t⟩
  refine ⟨SD.map e.symm.toEmbedding, Finset.map_nonempty.mpr hne, ?_, ?_, ?_⟩
  · intro t ht
    exact htest (e t) ((hS t).mp ht)
  · exact (serving_is_carried_along_a_renaming e maintained sufficient usesToRealize p _ SD
      hS).mpr hserves
  · rw [what_a_family_needs_is_carried_along_a_renaming e maintained sufficient usesToRealize _ SD
      hS]
    exact hneeds

/-- Every part drawn alone, of the distinctions as renamed. -/
theorem every_part_drawn_alone_is_carried_along_a_renaming (tested : D → Prop) (ST0 : Finset T)
    (SD0 : Finset D) (hS0 : ∀ t, t ∈ ST0 ↔ e t ∈ SD0)
    (h : APFPaper1.Source.EveryPartDrawnAlone maintained sufficient usesToRealize tested SD0) :
    APFPaper1.Source.EveryPartDrawnAlone maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) ST0 := by
  intro ST hsub
  have hSD : ST.map e.toEmbedding ⊆ SD0 := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hd
    exact (hS0 t).mp (hsub ht)
  obtain ⟨q, hq⟩ := h (ST.map e.toEmbedding) hSD
  refine ⟨q, drawing_exactly_is_carried_along_a_renaming e maintained sufficient usesToRealize
    tested q ST _ ?_ hq⟩
  intro t
  exact (Finset.mem_map' e.toEmbedding).symm

end

end APFB06
