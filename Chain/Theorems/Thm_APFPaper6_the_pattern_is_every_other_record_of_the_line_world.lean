/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_pattern_is_every_other_record_of_the_line_world
title: The regular pattern of joint records is pass 55's line world with every other record left out: the same order, at the records whose count and context are both even or both odd, and with no record that waits one layer in place
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 7ca7588df6cdfd857cac59209f4a2c452ce0dcd0de40059d9b2e411afc5a35fa), kept in Old/ as
 Thm_APFPaper6_the_pattern_is_every_other_record_of_the_line_world_pre-restating_v189_2026-11-21.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed,
 not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 8 modules of the two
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
source: Def_APFPaper6_LineWorld and Thm_APFPaper6_line_world_cone (pass 55: the order "at most as many
 contexts away as records later"; waiting_one_record_is_on_the_cone, the exception at one record);
 Def_APFPaper6_JointRecordOrder; Thm_APFPaper6_far_takes_records.
consumes_inputs: none. Both worlds are SUPPLIED.
statement: (the_pattern_sits_in_the_line_world) sending a record of the pattern to the line record with
 its layer as count and its bond as context keeps the order both ways. (and_it_is_every_other_record) a
 line record comes from the pattern exactly when its count and context total an even number.
 (no_record_of_the_pattern_waits_one_layer) no two records of the pattern are one layer apart at the same
 bond.
reading: pass 55 found that in the line world a record one count later at the same context read as on
 the cone, for want of a record between. That record is not a joint record of the pattern: a context's
 next record is with its other neighbour. With records taken as joint between two contexts the exception
 does not arise, and the order alone reads the cone everywhere.
not_claimed: that the pattern is forced; anything beyond the two supplied worlds.
-/
import Definitions.Def_APFPaper6_LineWorld
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_line_world_cone
import Theorems.Thm_APFPaper6_far_takes_records

set_option autoImplicit false
namespace APFPaper6.JointRecords

theorem the_pattern_sits_in_the_line_world (e f : ℤ × ℤ) :
    ((⟨layer e, bond e⟩ : APFPaper6.LineWorld.LineRecord) ≤ ⟨layer f, bond f⟩) ↔ e ≤ f := by
  rw [APFPaper6.LineWorld.le_iff, Prod.le_def]
  unfold layer bond
  dsimp only
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem and_it_is_every_other_record (x : APFPaper6.LineWorld.LineRecord) :
    (∃ e : ℤ × ℤ, layer e = x.count ∧ bond e = x.ctx) ↔ (x.count + x.ctx) % 2 = 0 := by
  constructor
  · rintro ⟨e, h1, h2⟩
    unfold layer at h1
    unfold bond at h2
    omega
  · intro h
    refine ⟨((x.count + x.ctx) / 2, (x.count - x.ctx) / 2), ?_, ?_⟩
    · unfold layer
      dsimp only
      omega
    · unfold bond
      dsimp only
      omega

theorem no_record_of_the_pattern_waits_one_layer :
    ¬ ∃ e f : ℤ × ℤ, layer f = layer e + 1 ∧ bond f = bond e := by
  rintro ⟨e, f, h1, h2⟩
  unfold layer at h1
  unfold bond at h2
  omega

end APFPaper6.JointRecords
