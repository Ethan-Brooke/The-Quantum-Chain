/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWavesKept3
title: Data for long waves under the kept rule with three directions: its table on a pattern, one record of it on a pattern at every place, and a ramp of a long-wave pattern for it
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 53792d3a82c17ea614b2fb79100cb7708362848993759a8456aa67e7d984a13e), kept in Old/ as
 Def_APFPaper6_LongWavesKept3_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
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
source: the author, 2026-11-19 11:41 HST (13:41 by his clock): "dig in here as proposed", after his ruling
 of 11:32 HST (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_TheKeptRule3 (pass 67); Def_APFPaper6_LongWaves3 (pass 65), whose patterns are used.
standing: SUPPLIED. Bare data. It meets no declared form. The definitions of pass 65 are not changed.
statement: tableStep3K is one record of the kept rule on a pattern of six numbers at a place: each heading
 gets its own number, and from each of the four headings a corner away that heading's number times
 minus (one and the corner's axis). fieldStep3K is one record of the kept rule on a pattern at every
 place: the table, then a hop along the new heading. ramp3K a b c d β is the pattern wave3 a b c d with a
 strength that rises along the pattern's direction, six for each unit of the direction, from the level
 β, with a fixed correction of minus three times each heading's number times its hop along the direction.
-/
import Definitions.Def_APFPaper6_TheKeptRule3
import Definitions.Def_APFPaper6_LongWaves3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One record of the kept table with three directions of space: every corner reversed. -/
def tableStep3K (x : Headings6) : Headings6 where
  px := plus5 x.px (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.py) (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.my) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.pz) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.mz)
  mx := plus5 x.mx (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.py) (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.my) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.pz) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.mz)
  py := plus5 x.py (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.px) (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.mx) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.pz) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.mz)
  my := plus5 x.my (qmul (⟨-1, 0, 0, 1⟩ : Num4) x.px) (qmul (⟨-1, 0, 0, -1⟩ : Num4) x.mx) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.pz) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.mz)
  pz := plus5 x.pz (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.px) (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.mx) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.py) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.my)
  mz := plus5 x.mz (qmul (⟨-1, 0, -1, 0⟩ : Num4) x.px) (qmul (⟨-1, 0, 1, 0⟩ : Num4) x.mx) (qmul (⟨-1, 1, 0, 0⟩ : Num4) x.py) (qmul (⟨-1, -1, 0, 0⟩ : Num4) x.my)

/-- One record of the kept rule on a pattern at every place. -/
def fieldStep3K (ψ : V3 → Headings6) (x : V3) : Headings6 :=
  ⟨(tableStep3K (ψ ⟨x.x - 1, x.y, x.z⟩)).px, (tableStep3K (ψ ⟨x.x + 1, x.y, x.z⟩)).mx,
    (tableStep3K (ψ ⟨x.x, x.y - 1, x.z⟩)).py, (tableStep3K (ψ ⟨x.x, x.y + 1, x.z⟩)).my,
    (tableStep3K (ψ ⟨x.x, x.y, x.z - 1⟩)).pz, (tableStep3K (ψ ⟨x.x, x.y, x.z + 1⟩)).mz⟩

/-- A ramp for the kept rule: `wave3 a b c d` with a strength that rises along its direction. -/
def ramp3K (a b c d β : ℤ) (x : V3) : Headings6 :=
  h6add
    (h6scale (β + 6 * dot (waveDir3 a b c d) x) (wave3 a b c d))
    (h6scale (-3) (headingTimes3 (waveDir3 a b c d) (wave3 a b c d)))

end APFPaper6.TurnRule3
