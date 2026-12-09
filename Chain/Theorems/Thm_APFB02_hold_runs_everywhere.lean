/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_hold_runs_everywhere
title: Where finitely many distinctions tell a region's states apart, a hold after which every combination of sides is still held runs at every state, is one to one and onto, can be taken again where it lands, and is undone by repeating it
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 699e887b86e91508f1740a70597685926a229336bfb32e6a293fd0826bc57e4b), kept in Old/ as
 Thm_APFB02_hold_runs_everywhere_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-14.1, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-14.1, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-17.2: "Five items. (1) Record in B02 a reading of its first sentence
 (reading_20261114_list_complete): the distinctions of a context are complete. No wording changed. (2) Add to
 B06, after its present text, the clause on records and the occupant, as current_wording, with
 amendment_20261116. (3) That clause carries, as its second sentence, the sentence on sufficiency. (4) Record
 in B07b a guard on its declared Lean form (formal_form_guard_20261116). No wording of B07b changed. (5) Add
 to B06, directly after the clause of item 2, the sentence "A process that keeps no record costs nothing.",
 as current_wording, with amendment_20261117. The original wording of every commitment is preserved. The bill
 as a sum of the costs of records is NOT added. No other commitment changed. No new proof; no live node
 changed; formal implementation and independent scope review pending."
 - 2026-11-17.4: "One item. Add to the end of B06's current wording two sentences, with amendment_20261117b:
 "A process that keeps no record changes nothing that is recorded." and "Every record a protocol keeps is the
 record of some tested distinction or family of tested distinctions, and is used for it." No other entry is
 changed. A revision 2026-11-17.3 was proposed with an earlier wording of the second sentence and was not
 installed."
 - 2026-11-18.2: "One item. The reading of B02's first sentence (reading_20261114_list_complete) is scoped to
 what is recorded. Its fields reading and recorded_consequence are reworded as the author confirmed on
 2026-11-18 13:36 HST: "The distinctions of a context are complete for what is recorded: potential states
 that every distinction of the context reads alike are recorded alike. They may differ in what they hold
 unrecorded. Then what can follow them tells them apart, and no side does." and "With the second sentence,
 every combination of sides is held by some potential state, and what is recorded of a potential state is
 fixed by its combination of sides. The physical objects of a context need not correspond one to one with the
 combinations of sides." Its fields terms, not_asserted, formal_reference and independence_record are
 redrafted to match. The block scoped_20261118 is added to the entry and keeps the reading as first recorded,
 word for word. The entry keeps its name. B02's two sentences are unchanged. No commitment is added, removed
 or reworded: B01, B03, B04, B05, B06, B07a and B07b are unchanged, and the commitments are eight. The
 changes of proposed revision 2026-11-18.1 are not in this revision."
 - 2026-11-18.3: "One item. The block cited_records_locations_20261118 is added. It records where the 13
 files cited in session folders dated before 2026-11-01 now resolve: in one shared folder in the library, APF
 Reference Docs/APF Reconstruction Spine/Cited records, by one rule; and also on the build machine, on the
 publishing box, and in a recovery zip. No cited path or hash is changed. No commitment, reading or
 definition is added, removed or reworded: B01, B02, B03, B04, B05, B06, B07a and B07b are unchanged, and the
 commitments are eight. The changes of proposed revision 2026-11-18.1 are not in this revision."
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 10 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-14.1. 5 of the 10 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts
 that type a sentence, a reading or a supplied world. This entry does not say that any of them is the form of
 an input.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-14.1. Where it names
 2026-11-14.1 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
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
source: the author, 2026-11-14 17:21 HST ("It sounds like we should be able to derive that!"). The second hold
 reading adopted 2026-11-14 11:33 HST (RULING_hold_readings_2026-11-14), typed for a hold that need not run
 everywhere in Def_APFB02_HoldWhereItRuns. "Told apart" (the author, 2026-11-14 03:12 HST), used here as the
 hypothesis that the distinctions tell the states apart. FOUNDATION_INPUTS B02, second sentence, enters
 only through the reading. Thm_APFPaper5_K3_undone_where_it_lands (pass 50, the three conditions).
consumes_inputs: none as a declared predicate. Hypotheses: finitely many distinctions (hD, the instance);
 the distinctions tell the states apart (hsep); the adopted reading (h2).
statement: (stillHeldAfterOn_univ_iff) where the hold runs at every state the reading is the form typed
 before. (hold_reaches_every_state) under hsep and h2, every state is where the hold takes some state it
 runs at. (hold_bijective) so the hold is one to one and onto. (hold_runs_everywhere) and it runs at every
 state. (hold_goes_on, hold_erases_nothing_where_it_runs) so it can be taken again where it lands, and
 erases nothing. (hold_undone) so every move of the hold is undone from where it lands.
reading: "can be taken again where it lands" (condition 2 of pass 50) is not a further sentence. It follows
 from the second hold reading said of the hold as it runs, with "told apart" and finitely many distinctions.
 So does "erases nothing", without the first hold reading. The three conditions of pass 50 all follow.
not_claimed: that this follows from the eight declared forms (the reading and "told apart" are not declared
 inputs; a world of the eight in which it fails is in Thm_APFPaper5_Worlds_pass_world_undone); that a
 region has finitely many distinctions; that the reading is meant of the hold as it runs.
-/
import Definitions.Def_APFB02_HoldWhereItRuns
import Theorems.Thm_APFPaper5_K3_undone_where_it_lands
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
open APFPaper5.K3

namespace APFB02

theorem stillHeldAfterOn_univ_iff {X D : Type*} (reads : D → X → Bool) (h : X → X) :
    StillHeldAfterOn reads (fun _ => True) h ↔ StillHeldAfter reads h := by
  constructor
  · intro hh S v
    obtain ⟨x, hx⟩ := hh S v
    exact ⟨x.1, hx⟩
  · intro hh S v
    obtain ⟨x, hx⟩ := hh S v
    exact ⟨⟨x, trivial⟩, hx⟩

theorem hold_reaches_every_state {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (runs : X → Prop) (h : X → X)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) (y : X) : ∃ x : X, runs x ∧ h x = y := by
  obtain ⟨x, hx⟩ := h2 Finset.univ (fun d => reads d y)
  exact ⟨x.1, x.2, hsep _ _ (fun d => hx d (Finset.mem_univ d))⟩

theorem states_finite {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y) : Finite X :=
  Finite.of_injective (fun (x : X) (d : D) => reads d x)
    (fun x y e => hsep x y (fun d => congrFun e d))

theorem hold_bijective {X D : Type*} [Fintype D] (reads : D → X → Bool) (runs : X → Prop)
    (h : X → X) (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) : Function.Bijective h := by
  have hF : Finite X := states_finite reads hsep
  have hsurj : Function.Surjective h := fun y => by
    obtain ⟨x, _, hx⟩ := hold_reaches_every_state reads runs h hsep h2 y
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem hold_runs_everywhere {X D : Type*} [Fintype D] (reads : D → X → Bool) (runs : X → Prop)
    (h : X → X) (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) (x0 : X) : runs x0 := by
  obtain ⟨x, hx, e⟩ := hold_reaches_every_state reads runs h hsep h2 (h x0)
  have e' : x = x0 := (hold_bijective reads runs h hsep h2).1 e
  rw [← e']
  exact hx

theorem hold_goes_on {X D : Type*} [Fintype D] (reads : D → X → Bool) (runs : X → Prop)
    (h : X → X) (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) : GoesOn (fun u v : X => runs u ∧ v = h u) :=
  fun _ v _ => ⟨h v, hold_runs_everywhere reads runs h hsep h2 v, rfl⟩

theorem hold_erases_nothing_where_it_runs {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (runs : X → Prop) (h : X → X)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) : ErasesNothing (fun u v : X => runs u ∧ v = h u) :=
  fun _ _ _ h1 h3 => (hold_bijective reads runs h hsep h2).1 (h1.2.symm.trans h3.2)

theorem hold_undone {X D : Type*} [Fintype D] (reads : D → X → Bool) (runs : X → Prop)
    (h : X → X) (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y)
    (h2 : StillHeldAfterOn reads runs h) :
    UndoneWhereItLands (fun u v : X => runs u ∧ v = h u) := by
  have hF : Finite X := states_finite reads hsep
  exact undone_of_erases_nothing_and_goes_on _ (fun _ _ _ h1 h3 => h1.2.trans h3.2.symm)
    (hold_erases_nothing_where_it_runs reads runs h hsep h2) (hold_goes_on reads runs h hsep h2)

end APFB02
