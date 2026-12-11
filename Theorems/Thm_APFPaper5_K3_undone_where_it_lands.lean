/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K3_undone_where_it_lands
title: A move that erases nothing, can be taken again from where it lands, and leads to finitely many places is undone by repeating it; each of the three conditions is needed
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 637e4a340c6b6ce0d84cf7cf0f24a0ee0693c8ea1f323cca1acce15bff8bc104), kept in Old/ as
 Thm_APFPaper5_K3_undone_where_it_lands_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-14.1. 1 of the 5 is a file of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts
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
source: the author's ruling of 2026-11-14 16:52 HST and question "Does this fall from the 8? What conditions
 are needed" (RULING_loses_nothing_across_contexts_2026-11-14). Thm_APFPaper5_K3_held_states_and_undo (this
 seat, 2026-11-13: undoing is repeating, on one set of states). The other Claude seat's
 TEE_UP_named_waiting_on_author_2026-11-14 ("what is needed is that the repeat is admitted"; not typed
 there). FOUNDATION_INPUTS is not consumed.
consumes_inputs: none. Plain mathematics about a relation on a set of places.
statement: (undone_of_erases_nothing_and_goes_on) on finitely many places, a move with one outcome that
 erases nothing and can be taken again from where it lands is undone, from where it lands, by repeating it.
 (undone_of_each_kind) the same for several kinds of move, each meeting the three conditions.
 (undoneWhereItLands_of_turnsLoseNothing) the first typed form of "loses nothing" gives the reading across
 contexts, on one set of states. (erasing_is_not_undone, one_way_is_not_undone, endless_is_not_undone)
 three small relations, each meeting two of the three conditions and failing the third, in which a move is
 not undone.
reading: the conditions are: nothing is erased; the move can be taken again where it lands; the places it
 can lead to are finitely many. Then undoing is repeating.
not_claimed: that any of the three follows from the declared inputs; that a physical move meets them. The
 three small relations are not worlds of the eight declared forms; the world that meets the eight and fails
 the reading is in Thm_APFPaper5_Worlds_pass_world_undone.
-/
import Definitions.Def_APFPaper5_K3_UndoneWhereItLands
import Definitions.Def_APFPaper5_K3_Continuity
import Theorems.Thm_APFPaper5_K3_held_states_and_undo

set_option autoImplicit false
namespace APFPaper5.K3

universe u

theorem undone_of_erases_nothing_and_goes_on {N : Type u} [Finite N] (mv : N → N → Prop)
    (hone : OneOutcome mv) (hinj : ErasesNothing mv) (hon : GoesOn mv) : UndoneWhereItLands mv := by
  intro u v huv
  obtain ⟨f, hf⟩ : ∃ f : {a : N // ∃ b, mv a b} → {a : N // ∃ b, mv a b}, ∀ s, mv s.1 (f s).1 :=
    ⟨fun s => ⟨Classical.choose s.2, hon _ _ (Classical.choose_spec s.2)⟩,
      fun s => Classical.choose_spec s.2⟩
  have finj : Function.Injective f := fun s t h =>
    Subtype.ext (hinj s.1 t.1 (f s).1 (hf s) (by rw [h]; exact hf t))
  have hstep : ∀ (k : ℕ) (s : {a : N // ∃ b, mv a b}),
      Relation.ReflTransGen mv s.1 (f^[k] s).1 := by
    intro k
    induction k with
    | zero => intro s; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail (ih s) (hf _)
  obtain ⟨k, n, hn, hk⟩ := every_state_comes_to_return f ⟨u, v, huv⟩
  have hret : f^[n] ⟨u, v, huv⟩ = ⟨u, v, huv⟩ := by
    have h1 : f^[k] (f^[n] ⟨u, v, huv⟩) = f^[k] ⟨u, v, huv⟩ := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact hk
    exact (finj.iterate k) h1
  have hfu : (f ⟨u, v, huv⟩).1 = v := hone u _ v (hf ⟨u, v, huv⟩) huv
  have hback : f^[n - 1] (f ⟨u, v, huv⟩) = ⟨u, v, huv⟩ := undo_is_a_repeat f _ n hn hret
  have h2 := hstep (n - 1) (f ⟨u, v, huv⟩)
  rw [hback, hfu] at h2
  exact h2

theorem undone_of_each_kind {N : Type u} [Finite N] {I : Type*} (mv : I → N → N → Prop)
    (h : ∀ i : I, OneOutcome (mv i) ∧ ErasesNothing (mv i) ∧ GoesOn (mv i)) :
    UndoneWhereItLands (fun u v : N => ∃ i : I, mv i u v) := by
  rintro u v ⟨i, hi⟩
  have key : ∀ a b : N, Relation.ReflTransGen (mv i) a b →
      Relation.ReflTransGen (fun u v : N => ∃ i : I, mv i u v) a b := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨i, hbc⟩
  exact key v u (undone_of_erases_nothing_and_goes_on (mv i) (h i).1 (h i).2.1 (h i).2.2 u v hi)

theorem undoneWhereItLands_of_turnsLoseNothing {S : Type u} (Adm : Set (S → S))
    (h : TurnsLoseNothing Adm) : UndoneWhereItLands (fun u v : S => ∃ f ∈ Adm, f u = v) := by
  rintro u v ⟨f, hf, hfu⟩
  obtain ⟨g, hg, hgf⟩ := h f hf
  exact Relation.ReflTransGen.single ⟨g, hg, by rw [← hfu]; exact hgf u⟩

/-- Everything goes to one place. One outcome, goes on, two places; it erases, and is not undone. -/
theorem erasing_is_not_undone :
    OneOutcome (fun _ v : Bool => v = true) ∧ GoesOn (fun _ v : Bool => v = true) ∧
      ¬ UndoneWhereItLands (fun _ v : Bool => v = true) := by
  refine ⟨fun _ _ _ h1 h2 => h1.trans h2.symm, fun _ _ _ => ⟨true, rfl⟩, fun h => ?_⟩
  have key : ∀ a b : Bool, Relation.ReflTransGen (fun _ v : Bool => v = true) a b →
      a = true → b = true := by
    intro a b hab
    induction hab with
    | refl => exact fun ha => ha
    | tail _ hbc _ => exact fun _ => hbc
  exact Bool.noConfusion (key true false (h false true rfl) rfl)

/-- One place leads to another and nothing leads on. One outcome, erases nothing, two places; it does not
go on, and is not undone. -/
theorem one_way_is_not_undone :
    OneOutcome (fun u v : Bool => u = false ∧ v = true) ∧
      ErasesNothing (fun u v : Bool => u = false ∧ v = true) ∧
      ¬ UndoneWhereItLands (fun u v : Bool => u = false ∧ v = true) := by
  refine ⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm, fun _ _ _ h1 h2 => h1.1.trans h2.1.symm,
    fun h => ?_⟩
  have key : ∀ a b : Bool, Relation.ReflTransGen (fun u v : Bool => u = false ∧ v = true) a b →
      a = true → b = true := by
    intro a b hab
    induction hab with
    | refl => exact fun ha => ha
    | tail _ hbc _ => exact fun _ => hbc.2
  exact Bool.noConfusion (key true false (h false true ⟨rfl, rfl⟩) rfl)

/-- Each place leads to the next, without end. One outcome, erases nothing, goes on; the places are not
finitely many, and no move is undone. -/
theorem endless_is_not_undone :
    OneOutcome (fun u v : ℕ => v = u + 1) ∧ ErasesNothing (fun u v : ℕ => v = u + 1) ∧
      GoesOn (fun u v : ℕ => v = u + 1) ∧ ¬ UndoneWhereItLands (fun u v : ℕ => v = u + 1) := by
  refine ⟨fun _ _ _ h1 h2 => h1.trans h2.symm,
    fun u u' v h1 h2 => Nat.succ.inj (h1.symm.trans h2), fun _ v _ => ⟨v + 1, rfl⟩, fun h => ?_⟩
  have key : ∀ a b : ℕ, Relation.ReflTransGen (fun u v : ℕ => v = u + 1) a b → a ≤ b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl a
    | tail _ hbc ih => exact le_trans ih (by rw [hbc]; exact Nat.le_succ _)
  exact absurd (key 1 0 (h 0 1 rfl)) (by decide)

end APFPaper5.K3
