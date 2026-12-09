/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_record_says_a_side_was_gained_and_not_that_it_is_held_now
title: A worked run at the place with three marks: after a gain on the first mark and a gain on the next, the other side of the first mark can be gained, and then both its records read true; without the gain on the next mark it cannot
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 23df73abcb7d03fc48b5888bf91fa37e7d6f588c82ae973e2e87e533634ecd99), kept in Old/ as
 Thm_APFPaper6_a_record_says_a_side_was_gained_and_not_that_it_is_held_now_pre-restating_v189_2026-11-21.lean.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 21 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 3 of the
 21 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
 reading or a supplied world. This entry does not say that any of them is the form of an input.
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
source: CONSULTED FIRST. As listed in Def_APFPaper6_MarkAndMaking. The pull-back seat's memo of its pass
 124 (two makings that do not commute), by its title and its typed world only; the memo was not read in
 full. This seat's Thm_APFPaper6_a_mark_and_a_making_at_a_place.
status: PROVED of a SUPPLIED world. No declared input is consumed.
consumes_inputs: none.
statement:
 - (the_other_side_cannot_be_gained_after_a_round_alone) from nothing recorded and a number wholly on the
   first heading: gain the first side of the first mark, go round the three axes, and the other side of
   the first mark cannot be gained.
 - (the_other_side_can_be_gained_after_a_gain_on_the_next_mark) gain the first side of the first mark,
   turn, gain the second side of the next mark, go on round, and the other side of the first mark can be
   gained; the run ends with both records of the first mark reading true, and the record of the next.
 - (a_record_says_a_side_was_gained_and_not_that_it_is_held_now) the two together.
not claimed: how often either side is gained. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- Gain the first side of the first mark, go round the three axes: the other side of the first mark
cannot be gained. -/
theorem the_other_side_cannot_be_gained_after_a_round_alone :
    ¬ ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.cross 1)
        (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false) (Word.nil 0))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y := by
  rintro ⟨y, y1, ⟨_, e1⟩, y2, ⟨_, e2⟩, y3, ⟨_, e3⟩, y4, ⟨_, e4⟩, y5, ⟨h5, _⟩, _⟩
  rw [e4, e3, e2, e1] at h5
  have h : SideOpen false (relay (relay (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4))))) := h5
  simp [SideOpen, relay, partOn] at h

/-- Gain the first side of the first mark, turn, gain the second side of the next mark, go on round:
the other side of the first mark can be gained, and the run ends with both records of the first mark
reading true, and the record of the next. -/
theorem the_other_side_can_be_gained_after_a_gain_on_the_next_mark :
    ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.mk 1 false)
        (Word.cons (Fr.cross 1) (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false)
          (Word.nil 0)))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y ∧
      y.1 (0, true) = true ∧ y.1 (0, false) = true ∧ y.1 (1, false) = true := by
  refine ⟨_, ⟨_, ⟨?_, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨?_, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩,
    _, ⟨?_, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · show SideOpen true (⟨1, 0, 0, 0⟩ : Num4)
    simp [SideOpen]
  · show SideOpen false (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4)))
    simp [SideOpen, relay, partOn]
  · show SideOpen false (relay (relay (partOn false (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4))))))
    simp [SideOpen, relay, partOn]
  · simp [act, made, Function.update]
  · simp [act, made, Function.update]
  · simp [act, made, Function.update]

/-- A record says a side was gained. It does not say the number is on that side now. -/
theorem a_record_says_a_side_was_gained_and_not_that_it_is_held_now :
    (¬ ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.cross 1)
        (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false) (Word.nil 0))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y) ∧
    ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.mk 1 false)
        (Word.cons (Fr.cross 1) (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false)
          (Word.nil 0)))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y ∧
      y.1 (0, true) = true ∧ y.1 (0, false) = true ∧ y.1 (1, false) = true :=
  ⟨the_other_side_cannot_be_gained_after_a_round_alone,
    the_other_side_can_be_gained_after_a_gain_on_the_next_mark⟩

end APFPaper6.MarkWorld
