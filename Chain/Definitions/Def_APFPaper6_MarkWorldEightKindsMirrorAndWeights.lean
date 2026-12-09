/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarkWorldEightKindsMirrorAndWeights
title: At the place with three marks: the eight kinds as a list, the key of a raw state, the mirror image of a number, a raw state, a fragment and a word, and the table of weights between the six headings
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 923f2684cf25fda8e77d0b2261e06669ed58cfc085933d653493b57f3b3f52a7), kept in Old/ as
 Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights_pre-restating_v189_2026-11-21.lean. No declaration is
 changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 13 modules of the two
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
source: CONSULTED FIRST. This seat's Def_APFPaper6_KindOfWhatIsHeldAtAMark and
 NOTE_derivation_pass_86 (its section 8: the count of eight kinds, the count of 512 and the remark on one
 hand were by hand; a score between sides of different marks was not typed). The world ledger's
 mismatch 4 (the bank's gauge template is one-handed; the test was to run when records entered the
 world). The author's word of 2026-11-19 23:32 HST: "complete the things undone".
status: SUPPLIED. Names for use in three theorem files of this pass.
statement: eightKinds is the list of eight kinds: every side shut; no side shut; one side shut, for each
 of the six. keyOf is how the six records read together with the kind. flipNum is the mirror image of a
 number: the parts on the two headings exchanged, the second of each pair turned over, one pair reversed.
 mirrorSt is the mirror image of a raw state: the mirror number, with the two records of each mark
 exchanged. mirrorFr and mirrorWord rename each side in a fragment and in a word. headingTable is one
 for a heading with itself, nought for the two headings of one axis, and a half for headings of
 different axes.
-/
import Definitions.Def_APFPaper6_KindOfWhatIsHeldAtAMark
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The eight kinds: every side shut (nothing held); no side shut; one side shut, for each of the six. -/
def eightKinds : Finset (Fin 3 × Bool → Bool) :=
  insert (fun _ => true) (insert (fun _ => false)
    (Finset.univ.image (fun i : Fin 3 × Bool => fun j => decide (j = i))))

/-- The key of a raw state: how its six records read, and its kind. -/
def keyOf (x : St) : (Rc → Bool) × (Fin 3 × Bool → Bool) := (x.1, kindOf x.2)

/-- The mirror image of a number. -/
def flipNum (q : Num4) : Num4 := ⟨q.y, -q.z, -q.r, q.x⟩

/-- The mirror image of a raw state: the mirror number, with the two records of each mark exchanged. -/
def mirrorSt (x : St) : St := (fun r => x.1 (r.1, !r.2), flipNum x.2)

/-- A fragment with its side renamed. -/
def mirrorFr : {g h : Fin 3} → Fr g h → Fr g h
  | _, _, .rd k s => .rd k (!s)
  | _, _, .mk k s => .mk k (!s)
  | _, _, .cross k => .cross k

/-- A word with every side renamed. -/
def mirrorWord : {g h : Fin 3} → Word Fr g h → Word Fr g h
  | _, _, Word.nil g => Word.nil g
  | _, _, Word.cons f w => Word.cons (mirrorFr f) (mirrorWord w)

/-- The table of weights between the six headings: one for a heading with itself, nought for the two
headings of one axis, a half for headings of different axes. -/
noncomputable def headingTable : Fin 3 × Bool → Fin 3 × Bool → ℝ := fun i j =>
  if i = j then 1 else if i.1 = j.1 then 0 else 1 / 2

end APFPaper6.MarkWorld
