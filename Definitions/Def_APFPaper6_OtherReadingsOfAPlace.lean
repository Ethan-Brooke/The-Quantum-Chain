/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_OtherReadingsOfAPlace
title: Other readings of the two-part number of a place as two components: along the next axis, with the two headings exchanged, with the sign on one heading changed; the moves of the K layer's mark space that go with them; and what a turn of the mark space is
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 0f61d9d06adbf79b6e29d3237ccb9420993131b88958c064d6f6d7360743075e), kept in Old/ as
 Def_APFPaper6_OtherReadingsOfAPlace_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 25 modules of the two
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
source: Def_APFPaper6_PlaceAsCarrier (pass 81), whose header says the reading is this seat's choice;
 Def_APFPaper6_MarkAndMaking (pass 86) for the turn to the next axis;
 Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights (pass 87) for the mirror image;
 Def_APFPaper5_K3_ThreeDirections and MarkOfHeld (the K layer, 2026-11-12 to 14). The world ledger's
 mismatch 2: "Still to do: show another choice is a turn of the mark space." The author's word of
 2026-11-20 00:09 HST: "We are on the right path. Let's continue."
status: SUPPLIED. Names for readings and for moves of the mark space. IsTurnOfMarkSpace is this seat's
 wording of a turn: it keeps the product of two directions and it keeps the hand, said by the cross
 product. Nothing on file defines a turn of the mark space; this is a definition offered, not a ruling.
statement: heldOfNum q is the pass 81 reading of a number. exchangeHeadings, signOnOneHeading and
 reverseNum are other readings. thirdTurn, halfTurnAboutFirst, halfTurnAboutThird and reverseDir are
 moves of the mark space. IsTurnOfMarkSpace T says T keeps the product and the cross product.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The two-part number of a place as two held components of the K layer: the reading of pass 81. -/
def heldOfNum (q : Num4) : APFPaper5.K3.Held2 := heldOf q.r q.x q.y q.z

/-- The reading with the two headings of the mark exchanged. -/
def exchangeHeadings (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

/-- The reading with the sign of the part on one heading changed. -/
def signOnOneHeading (q : Num4) : Num4 := ⟨q.r, q.x, -q.y, -q.z⟩

/-- The reverse of a number. -/
def reverseNum (q : Num4) : Num4 := ⟨-q.r, -q.x, -q.y, -q.z⟩

/-- A third of a turn of the mark space about the direction that leans equally on the three axes. -/
def thirdTurn (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨v.z, v.x, v.y⟩

/-- A half turn of the mark space about its first axis. -/
def halfTurnAboutFirst (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨v.x, -v.y, -v.z⟩

/-- A half turn of the mark space about its third axis. -/
def halfTurnAboutThird (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨-v.x, -v.y, v.z⟩

/-- Every direction of the mark space reversed. -/
def reverseDir (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨-v.x, -v.y, -v.z⟩

/-- A turn of the mark space: it keeps the product of two directions, and it keeps the hand. -/
def IsTurnOfMarkSpace (T : APFPaper5.K3.V3 → APFPaper5.K3.V3) : Prop :=
  (∀ u v : APFPaper5.K3.V3, APFPaper5.K3.dot3 (T u) (T v) = APFPaper5.K3.dot3 u v) ∧
    (∀ u v : APFPaper5.K3.V3, T (APFPaper5.K3.cross3 u v) = APFPaper5.K3.cross3 (T u) (T v))

end APFPaper6.MarkWorld
