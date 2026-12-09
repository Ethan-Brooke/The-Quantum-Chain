/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives
title: What the reduced B06 gives once its seventh sentence is said of every process: the form of pass 96 and with it sentence 10; the floor on every word that keeps a record; an initial segment never bills more, so prefix restriction holds and the whole-word class is the hereditary class; a word done twice bills as done once; a word followed by another never bills more than the two bills added
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 eee4d7a5c36668337c00cfeca174132eb36daa7bb4aa234daf24e3fe70bff86c), kept in Old/ as
 Thm_APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives_pre-restating_v189_2026-11-21.lean.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 17 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput,
 Def_APF_B06_DeclaredInput. B01: unchanged since 2026-11-18.3. B06: this module holds AmendedB06_20260914, of
 which the installed file says, under designated_encodings: "AmendedB06_20260914 only; no qualified-admission
 strengthening." The first four sentences of B06 are unchanged. What follows them was replaced in part at
 2026-11-20.2, as quoted above, and for that amendment the installed file gives formal_fidelity_status
 "PROPOSED_NOT_CERTIFIED". A use of AmendedB06_20260914 is not a use of any later sentence of B06. Modules
 named as proposed forms among them: Def_APF_B06_DeclaredInput_r2_proposed,
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, Def_APF_B06_DeclaredInput_r2_proposed_on_words.
 They are drafts of forms by this seat and are not certified: for the amendments, the reading and the guard
 they type, the installed file gives formal_fidelity_status "PROPOSED_NOT_CERTIFIED". 1 of the 17 is a file
 of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a reading or a
 supplied world. This entry does not say that any of them is the form of an input.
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
source: CONSULTED FIRST. As the header of Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
 lists. Thm_APFPaper1_Cont_prefix_restriction, in this tree (the statements of cont_prefix and
 contHereditary_iff_cont), imported. The pull-back seat's Def_APFPaper1_NarrowFloorOnWords
 (MakingARecordCostsTheFloor), bytes unchanged, imported. Its
 Thm_APFPaper1_Cont_prefix_from_sum_and_keep (pass of 2026-11-14) was read: it proves the same two
 facts on prefixes from the reading SUM with a cost for each record and a clause on keeping; it is
 not imported, the proofs here being direct for keeping fragment by fragment.
status: PROVED, each from the PROPOSED form as its one hypothesis, save the two lemmas on what a word
 keeps, which have no hypothesis. The form is this seat's proposal and not a declared form. Nothing
 here is from the eight declared inputs.
consumes_inputs: none in a declared form.
statement:
 - (what_a_joined_word_keeps, an_initial_segment_keeps_nothing_the_whole_word_does_not) keeping
   fragment by fragment, with no hypothesis.
 - (the_bill_on_processes_gives_the_form_on_words, the_bill_on_processes_gives_sentence_10) the form
   of pass 96 follows, and with it "A process that keeps no record costs nothing".
 - (a_word_that_keeps_a_record_bills_at_least_epsilon,
   the_bill_on_processes_gives_the_narrow_floor_on_words) the floor, of every word; and the pull-back
   seat's MakingARecordCostsTheFloor.
 - (an_initial_segment_never_bills_more, an_initial_segment_of_a_continuation_is_a_continuation,
   the_whole_word_class_is_the_hereditary_class) the Supplement's C3 for the whole-word class.
 - (a_word_done_twice_bills_as_done_once)
 - (a_word_followed_by_another_never_bills_more_than_the_two_bills_added) in one ledger.
not claimed: that the proposed form is faithful to the sentence; that the form of pass 96 does not
 already give these (not typed either way); contiguous-subword heredity, which also needs a clause on
 capacities. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Definitions.Def_APFPaper1_NarrowFloorOnWords
import Theorems.Thm_APFPaper1_Cont_prefix_restriction

set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

section keeping

variable {Context : Type*} {Frag : Context → Context → Type*} {Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]

/-- What a joined word keeps: what its first part keeps together with what its second part keeps. -/
theorem what_a_joined_word_keeps (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (g : Context) : ∀ {a b c : Context} (v : Word Frag a b) (u : Word Frag b c),
      keptByFragments keptFrag g (v.append u) =
        keptByFragments keptFrag g v ∪ keptByFragments keptFrag g u
  | _, _, _, Word.nil _, u => by
      show keptByFragments keptFrag g u = ∅ ∪ keptByFragments keptFrag g u
      rw [Finset.empty_union]
  | _, _, _, Word.cons f v', u => by
      show keptFrag g _ _ f ∪ keptByFragments keptFrag g (v'.append u) =
        (keptFrag g _ _ f ∪ keptByFragments keptFrag g v') ∪ keptByFragments keptFrag g u
      rw [what_a_joined_word_keeps keptFrag g v' u, Finset.union_assoc]

/-- An initial segment keeps nothing the whole word does not keep. -/
theorem an_initial_segment_keeps_nothing_the_whole_word_does_not
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) (g : Context)
    (v w : WordFrom Frag g) (hpre : IsPrefix v w) :
    keptByFragments keptFrag g v.2 ⊆ keptByFragments keptFrag g w.2 := by
  obtain ⟨u, hu⟩ := hpre
  rw [hu, what_a_joined_word_keeps keptFrag g v.2 u]
  exact Finset.subset_union_left

end keeping

section

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- With the bill said of every process, the form of pass 96 follows. -/
theorem the_bill_on_processes_gives_the_form_on_words
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon := by
  obtain ⟨hocc, hall, h11⟩ := h
  refine ⟨⟨hocc, fun g => ?_⟩, ?_, h11⟩
  · obtain ⟨h5, h6, heps, hbill, h8⟩ := hall g
    exact ⟨h5, h6, ⟨heps, fun p => keptByFragments keptFrag g p.val.2,
      ⟨fun _ => rfl, fun p => hbill p.val⟩⟩, h8⟩
  · intro g w hk
    obtain ⟨_, _, _, hbill, _⟩ := hall g
    have h0 : (calibration g (resource g w) : ℝ) = 0 := by
      rw [hbill w, hk, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact NNReal.coe_eq_zero.mp h0

/-- Sentence 10 follows: every word that keeps no record bills nothing. -/
theorem the_bill_on_processes_gives_sentence_10
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    FreeOnWords resource calibration keptFrag :=
  (the_bill_on_processes_gives_the_form_on_words step resource calibration C D protocols J
    actualJoint keptFrag sufficient usesToRealize tested epsilon h).2.1

/-- Every word that keeps a record bills at least epsilon. -/
theorem a_word_that_keeps_a_record_bills_at_least_epsilon
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (w : WordFrom Frag g) (hk : keptByFragments keptFrag g w.2 ≠ ∅) :
    epsilon g ≤ (calibration g (resource g w) : ℝ) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  rw [hbill w]
  have hn : 1 ≤ (keptByFragments keptFrag g w.2).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hk)
  have hc : (1 : ℝ) ≤ ((keptByFragments keptFrag g w.2).card : ℝ) := Nat.one_le_cast.mpr hn
  calc epsilon g = epsilon g * 1 := (mul_one _).symm
    _ ≤ epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc heps.le

/-- The pull-back seat's narrow floor on words, typed by records, follows. -/
theorem the_bill_on_processes_gives_the_narrow_floor_on_words
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    APFPaper1.NarrowOnWords.MakingARecordCostsTheFloor resource calibration keptFrag
      (fun g => (epsilon g).toNNReal) := by
  refine ⟨fun g => Real.toNNReal_pos.mpr (h.2.1 g).2.2.1, fun g W hk => ?_⟩
  exact Real.toNNReal_le_iff_le_coe.mpr
    (a_word_that_keeps_a_record_bills_at_least_epsilon step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon h g ⟨g, W⟩ hk)

/-- An initial segment of a word never bills more than the word. -/
theorem an_initial_segment_never_bills_more
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    PrefixMonotone resource calibration := by
  obtain ⟨_, hall, _⟩ := h
  intro g v w hpre
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  have hsub := an_initial_segment_keeps_nothing_the_whole_word_does_not keptFrag g v w hpre
  have hc : ((keptByFragments keptFrag g v.2).card : ℝ) ≤
      ((keptByFragments keptFrag g w.2).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hr : (calibration g (resource g v) : ℝ) ≤ (calibration g (resource g w) : ℝ) := by
    rw [hbill v, hbill w]
    exact mul_le_mul_of_nonneg_left hc heps.le
  exact NNReal.coe_le_coe.mp hr

/-- The Supplement's C3 for the whole-word class: an initial segment of a continuation is a
continuation. -/
theorem an_initial_segment_of_a_continuation_is_a_continuation
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (x : Raw g)
    (v w : WordFrom Frag g) (hpre : IsPrefix v w) (hw : Cont step resource calibration C g x w) :
    Cont step resource calibration C g x v :=
  cont_prefix step resource calibration C
    (an_initial_segment_never_bills_more step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon h) g x v w hpre hw

/-- The whole-word class is the hereditary class. -/
theorem the_whole_word_class_is_the_hereditary_class
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (x : Raw g)
    (w : WordFrom Frag g) :
    ContHereditary step resource calibration C g x w ↔ Cont step resource calibration C g x w :=
  contHereditary_iff_cont step resource calibration C
    (an_initial_segment_never_bills_more step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon h) g x w

/-- A word that begins and ends in a context, done twice, bills as done once. -/
theorem a_word_done_twice_bills_as_done_once
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (W : Word Frag g g) :
    calibration g (resource g ⟨g, W.append W⟩) = calibration g (resource g ⟨g, W⟩) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, _, hbill, _⟩ := hall g
  apply NNReal.eq
  rw [hbill ⟨g, W.append W⟩, hbill ⟨g, W⟩]
  show epsilon g * ((keptByFragments keptFrag g (W.append W)).card : ℝ) =
    epsilon g * ((keptByFragments keptFrag g W).card : ℝ)
  rw [what_a_joined_word_keeps keptFrag g W W, Finset.union_self]

/-- In one ledger, a word followed by another never bills more than the two bills added. -/
theorem a_word_followed_by_another_never_bills_more_than_the_two_bills_added
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) {k : Context}
    (v : Word Frag g g) (u : Word Frag g k) :
    (calibration g (resource g ⟨k, v.append u⟩) : ℝ) ≤
      (calibration g (resource g ⟨g, v⟩) : ℝ) + (calibration g (resource g ⟨k, u⟩) : ℝ) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  rw [hbill ⟨k, v.append u⟩, hbill ⟨g, v⟩, hbill ⟨k, u⟩]
  show epsilon g * ((keptByFragments keptFrag g (v.append u)).card : ℝ) ≤
    epsilon g * ((keptByFragments keptFrag g v).card : ℝ) +
      epsilon g * ((keptByFragments keptFrag g u).card : ℝ)
  rw [what_a_joined_word_keeps keptFrag g v u, ← mul_add]
  have hcard := Finset.card_union_le (keptByFragments keptFrag g v) (keptByFragments keptFrag g u)
  have hc : (((keptByFragments keptFrag g v ∪ keptByFragments keptFrag g u).card : ℕ) : ℝ) ≤
      (((keptByFragments keptFrag g v).card + (keptByFragments keptFrag g u).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  rw [Nat.cast_add] at hc
  exact mul_le_mul_of_nonneg_left hc heps.le

end

end APFB06
