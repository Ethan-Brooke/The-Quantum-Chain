/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_undone
title: "Every admitted move can be undone from where it lands" does not follow from the eight declared forms; in the pass world it holds exactly when the pass can be taken again where it lands, and the undo cannot be made from the context the mark left
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 a4e31cb8445eb8ccedf46f3050d603acadb36d2d1fd8f24e07cdd86bb2d6f16f), kept in Old/ as
 Thm_APFPaper5_Worlds_pass_world_undone_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 29 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput,
 Def_APF_B02_DeclaredInput, Def_APF_B03_DeclaredInput_r2, Def_APF_B04_DeclaredInput,
 Def_APF_B05_DeclaredInput_r2, Def_APF_B06_DeclaredInput, Def_APF_B07a_DeclaredInput,
 Def_APF_B07b_DeclaredInput. B01: unchanged since 2026-11-14.1. B02: its two sentences are unchanged since
 2026-11-14.1; a reading of its first sentence was recorded at 2026-11-17.2 and scoped at 2026-11-18.2, and
 no wording of B02 changed. B03: retired as an input at 2026-11-20.2 and kept as a derived statement. The
 installed file says: "A dependency on B03 is a dependency on its declared form, which is unchanged. From
 revision 2026-11-20.2 that form is a derived statement and not an input. The derivation is a draft and is
 not certified: until it is admitted through the gate, a node that consumes B03 is conditional on it. Resolve
 it before foundation certification. Do not treat an old use of B03 as a use of B06." B04: unchanged since
 2026-11-14.1. B05: retired as an input at 2026-11-20.2 and kept as a derived statement. The installed file
 says: "A dependency on B05 is a dependency on its declared form, which is unchanged. From revision
 2026-11-20.2 that form is a derived statement and not an input. The derivation is a draft and is not
 certified: until it is admitted through the gate, a node that consumes B05 is conditional on it. Resolve it
 before foundation certification. Do not treat an old use of B05 as a use of B06." B06: this module holds
 AmendedB06_20260914, of which the installed file says, under designated_encodings: "AmendedB06_20260914
 only; no qualified-admission strengthening." The first four sentences of B06 are unchanged. What follows
 them was added at 2026-11-17.2 and 2026-11-17.4 and replaced in part at 2026-11-20.2, as quoted above, and
 for that amendment the installed file gives formal_fidelity_status "PROPOSED_NOT_CERTIFIED". A use of
 AmendedB06_20260914 is not a use of any later sentence of B06. B07a (A2): wording, scope and form unchanged;
 it gained a note at 2026-11-20.2 (note_20261120_protocol_binding). The installed file gives its
 formal_fidelity_status as "NOT_CERTIFIED_BY_THIS_RECORD_CORRECTION": the formal fidelity of A2 is NOT
 CERTIFIED. B07b: wording and scope unchanged; at 2026-11-17.2 a guard on its declared Lean form was recorded
 (formal_form_guard_20261116), with the guarded form proposed and not certified, and this module holds the
 form without the guard, APFB07b.BWUniqueMinimum; it gained a note at 2026-11-20.2
 (note_20261120_protocol_binding). The installed file gives its formal_fidelity_status as
 "NOT_CERTIFIED_BY_THIS_RECORD_CORRECTION". Modules named as proposed forms among them:
 Def_APF_B02_DeclaredInput_r2_proposed. They are drafts of forms by this seat and are not certified: for the
 amendments, the reading and the guard they type, the installed file gives formal_fidelity_status
 "PROPOSED_NOT_CERTIFIED". 8 of the 29 are files of the two seats named for an input (Def_APFB.. or
 Thm_APFB..): drafts that type a sentence, a reading or a supplied world. This entry does not say that any of
 them is the form of an input.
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
source: supplied data (Def_APFPaper5_Worlds_PassWorld, Def_APFPaper5_Worlds_PassWorld_Move). The author's
 ruling of 2026-11-14 16:52 HST and question "Does this fall from the 8? What conditions are needed"
 (RULING_loses_nothing_across_contexts_2026-11-14). Codebank apf/core.py, check_L_irr (irreversibility as
 limited access: what is committed across two interfaces cannot be freed by an operation at one of them;
 every state stays admissible). The declared forms of FOUNDATION_INPUTS.json B01 to B07b are proved of the
 data in Thm_APFPaper5_Worlds_pass_world_eight and used here.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
statement: (passMove_one_outcome, passMove_erases_nothing) in both settings the pass has one outcome and
 erases nothing. (passMove_goes_on_with_the_way_back, passMove_undone_with_the_way_back) with the way back
 it can be taken again where it lands, so by Thm_APFPaper5_K3_undone_where_it_lands every pass is undone.
 (passMove_does_not_go_on_without_it, passMove_not_undone_without_it) without the way back it cannot be
 taken again where it lands and is not undone. (eight_hold_and_not_undone) the eight declared forms hold
 in that setting. (departed_context_cannot_bring_it_back, pass_not_undone_from_where_it_left) in both
 settings, once the mark has left a context no word that starts at that context changes the state.
 (undone_only_from_where_it_lands) so with the way back the pass is undone from where it landed and by no
 word from where it left.
reading: the reading adopted at 16:52 HST is independent of the eight declared forms. Of the three
 conditions that give it, the one the two settings differ in is that the move can be taken again where it
 lands. The undo is made at the context where the mark landed and cannot be made at the context it left,
 which is the shape of the codebank's L_irr.
not_claimed: that L_irr is derived here, or that this world is the witness of that check; that the reading
 holds physically; that the eight declared forms fail to give the other two conditions in general (for
 "erases nothing" see World U of pass 20 and World M of pass 41).
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld_Move
import Theorems.Thm_APFPaper5_Worlds_pass_world_passing
import Theorems.Thm_APFPaper5_K3_undone_where_it_lands

set_option autoImplicit false
open APFPaper1.Continuation APFPaper5.K3

namespace APFPaper5.Worlds.PassWorld

theorem other_injective (g h : Ctx) (e : other g = other h) : g = h := by
  cases g <;> cases h <;> first | rfl | exact absurd e (by decide)

theorem passMove_one_outcome (ret : Bool) : OneOutcome (passMove ret) :=
  fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

theorem passMove_erases_nothing (ret : Bool) : ErasesNothing (passMove ret) := by
  intro u u' v h1 h2
  have e : (other u.1, flip u.2) = (other u'.1, flip u'.2) := h1.2.symm.trans h2.2
  have e1 : u.1 = u'.1 := other_injective _ _ (congrArg Prod.fst e)
  have e2 : flip u.2 = flip u'.2 := congrArg Prod.snd e
  have e3 : u.2 = u'.2 := by
    rw [← flip_flip u.2, ← flip_flip u'.2, e2]
  exact Prod.ext e1 e3

theorem passMove_goes_on_with_the_way_back : GoesOn (passMove true) := by
  intro u v h
  refine ⟨(other v.1, flip v.2), ?_, rfl⟩
  rw [h.2]
  exact (pass_is_undone_with_the_way_back u.1 u.2 h.1).1

theorem passMove_undone_with_the_way_back : UndoneWhereItLands (passMove true) := by
  have hF : Finite Ctx := Finite.of_surjective (fun b : Bool => cond b Ctx.A Ctx.B) (by
    intro c
    cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  exact undone_of_erases_nothing_and_goes_on (passMove true) (passMove_one_outcome true)
    (passMove_erases_nothing true) passMove_goes_on_with_the_way_back

theorem occupant_passes (ret : Bool) : passMove ret (Ctx.A, occ Ctx.A) (Ctx.B, occ Ctx.B) :=
  ⟨(pass_admitted_iff ret Ctx.A (occ Ctx.A)).mpr ⟨rfl, rfl, fun h => absurd h (by decide)⟩, rfl⟩

theorem no_pass_from_B_without_the_way_back (x : G) (w : Ctx × G) :
    ¬ passMove false (Ctx.B, x) w :=
  fun h => return_pass_not_admitted x h.1

theorem passMove_does_not_go_on_without_it : ¬ GoesOn (passMove false) := by
  intro h
  obtain ⟨w, hw⟩ := h _ _ (occupant_passes false)
  exact no_pass_from_B_without_the_way_back _ w hw

theorem passMove_not_undone_without_it : ¬ UndoneWhereItLands (passMove false) := by
  intro h
  have hback := h _ _ (occupant_passes false)
  rcases Relation.ReflTransGen.cases_head hback with e | ⟨c, hc, _⟩
  · exact absurd (congrArg Prod.fst e) (by decide)
  · exact no_pass_from_B_without_the_way_back _ c hc

theorem eight_hold_and_not_undone :
    EightHold false {⟨Ctx.A, align false Ctx.A⟩} ∧ ¬ UndoneWhereItLands (passMove false) :=
  ⟨eight_hold false Ctx.A, passMove_not_undone_without_it⟩

theorem departed_context_cannot_bring_it_back (ret : Bool) {g h : Ctx} (w : Word Frag g h)
    (x y : G) (hx : here g x = false) (hrun : Executes (step ret) w x y) : y = x := by
  induction w generalizing x with
  | nil g => exact hrun.symm
  | cons f w ih =>
    obtain ⟨y', ⟨hr, hy'⟩, hrest⟩ := hrun
    cases f
    · have h1 : here _ x = true := hr.2
      rw [hx] at h1
      exact Bool.noConfusion h1
    · have hgk := hr.1
      subst hgk
      have e : y' = x := hy'
      rw [← e]
      exact ih y' (by rw [e]; exact hx) hrest
    · have h1 : here _ x = true := hr.2.1
      rw [hx] at h1
      exact Bool.noConfusion h1

theorem pass_not_undone_from_where_it_left (ret : Bool) (g : Ctx) (x : G)
    (hx : K ret g x (wPass g)) (h : Ctx) (w : Word Frag g h) (y : G)
    (hrun : Executes (step ret) w (flip x) y) : y ≠ x := by
  have h1 : here g x = true := ((pass_admitted_iff ret g x).mp hx).1
  have h2 : here g (flip x) = false := (mark_arrives g x h1).1
  rw [departed_context_cannot_bring_it_back ret w (flip x) y h2 hrun]
  intro e
  have h' : (!x.1) = x.1 := congrArg Prod.fst e
  cases hx1 : x.1 <;> rw [hx1] at h' <;> exact absurd h' (by decide)

theorem undone_only_from_where_it_lands (g : Ctx) (x : G) (hx : K true g x (wPass g)) :
    (K true (other g) (flip x) (wPass (other g)) ∧
        Executes (step true) (wPass (other g)).2 (flip x) x) ∧
      ∀ (h : Ctx) (w : Word Frag g h) (y : G), Executes (step true) w (flip x) y → y ≠ x :=
  ⟨pass_is_undone_with_the_way_back g x hx,
    fun h w y hrun => pass_not_undone_from_where_it_left true g x hx h w y hrun⟩

end APFPaper5.Worlds.PassWorld
