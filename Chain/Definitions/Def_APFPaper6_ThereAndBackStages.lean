/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_ThereAndBackStages
title: The pattern, and what is laid on it, after each of six records of the axes taken there and back, from a ramp of a two-part number on the first axis
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 ef9117efd8735032e80c433e157b60b7838eac8ae755c66f742ceddc37c0de08), kept in Old/ as
 Def_APFPaper6_ThereAndBackStages_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 10 modules of the two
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
source: Def_APFPaper6_ThereAndBack (pass 75); Def_APFPaper6_OneAxisRule (pass 74). The author's "Proceed" of
 2026-11-19 14:47 HST.
status: SUPPLIED. Worked out by a script (sandbox, /home/claude/gen76/stage.py) that runs the rule in
 symbols. Nothing rests on the script: each definition here is used by a theorem of
 Thm_APFPaper6_six_records_there_and_back that proves it is what one record makes of the one before.
statement: thereBackPattern k is the pattern whose strength rises along the ramp's direction after k
 records; thereBackLaid k is the fixed pattern laid on it. Records one and two are corners onto the next
 axis, three goes straight on, four and five are corners onto the axis before, six goes straight on. The
 pattern after three records is the pattern after two, and after six the pattern after five.
-/
import Definitions.Def_APFPaper6_ThereAndBack

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The rising pattern after one record there and back: on the two headings along the second axis. -/
def thereBackPattern1 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨a - d, b + c, b + c, a - d⟩,
    ⟨a + d, b - c, -b + c, -a - d⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- The rising pattern after two records there and back: on the two headings along the third axis. -/
def thereBackPattern2 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨2*(a - c), 2*(b - d), -2*(a - c), 2*(b - d)⟩,
    ⟨2*(a + c), 2*(b + d), 2*(a + c), -2*(b + d)⟩⟩

/-- The rising pattern after four records there and back: back on the two headings along the second axis. -/
def thereBackPattern4 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(a - d), 4*(b + c), 4*(b + c), 4*(a - d)⟩,
    ⟨4*(a + d), 4*(b - c), -4*(b - c), -4*(a + d)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- The rising pattern after five records there and back: back on the two headings along the first axis: sixteen times the number started from. -/
def thereBackPattern5 (a b c d : ℤ) : Headings6 :=
  ⟨⟨16*a, 16*b, 0, 0⟩,
    ⟨0, 0, 16*c, -16*d⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after one record there and back. -/
def thereBackLaid1 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨2*(a - d)*(a*d - b*c), 2*(b + c)*(a*d - b*c), 2*(b + c)*(a*d - b*c), 2*(a - d)*(a*d - b*c)⟩,
    ⟨-2*(a + d)*(a*d - b*c), -2*(b - c)*(a*d - b*c), 2*(b - c)*(a*d - b*c), 2*(a + d)*(a*d - b*c)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after two records there and back. -/
def thereBackLaid2 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(a^2*c - a*c^2 - a*d^2 + b^2*c), 4*(a^2*d + b^2*d - b*c^2 - b*d^2), -4*(a^2*c - a*c^2 - a*d^2 + b^2*c), 4*(a^2*d + b^2*d - b*c^2 - b*d^2)⟩,
    ⟨-4*(a^2*c + a*c^2 + a*d^2 + b^2*c), -4*(a^2*d + b^2*d + b*c^2 + b*d^2), -4*(a^2*c + a*c^2 + a*d^2 + b^2*c), 4*(a^2*d + b^2*d + b*c^2 + b*d^2)⟩⟩

/-- What is laid on the rising pattern after three records there and back. -/
def thereBackLaid3 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨4*(2*a^2*c + a*b*d - 2*a*c^2 - a*d^2 + b^2*c - b*c*d), 4*(a^2*d + a*b*c - a*c*d + 2*b^2*d - b*c^2 - 2*b*d^2), -4*(2*a^2*c + a*b*d - 2*a*c^2 - a*d^2 + b^2*c - b*c*d), 4*(a^2*d + a*b*c - a*c*d + 2*b^2*d - b*c^2 - 2*b*d^2)⟩,
    ⟨-4*(2*a^2*c + a*b*d + 2*a*c^2 + a*d^2 + b^2*c + b*c*d), -4*(a^2*d + a*b*c + a*c*d + 2*b^2*d + b*c^2 + 2*b*d^2), -4*(2*a^2*c + a*b*d + 2*a*c^2 + a*d^2 + b^2*c + b*c*d), 4*(a^2*d + a*b*c + a*c*d + 2*b^2*d + b*c^2 + 2*b*d^2)⟩⟩

/-- What is laid on the rising pattern after four records there and back. -/
def thereBackLaid4 (a b c d : ℤ) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨16*(a^2*d - a*c^2 - a*d^2 + b^2*d), -16*(a^2*c + b^2*c + b*c^2 + b*d^2), -16*(a^2*c + b^2*c + b*c^2 + b*d^2), 16*(a^2*d - a*c^2 - a*d^2 + b^2*d)⟩,
    ⟨-16*(a^2*d + a*c^2 + a*d^2 + b^2*d), 16*(a^2*c + b^2*c - b*c^2 - b*d^2), -16*(a^2*c + b^2*c - b*c^2 - b*d^2), 16*(a^2*d + a*c^2 + a*d^2 + b^2*d)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after five records there and back. -/
def thereBackLaid5 (a b c d : ℤ) : Headings6 :=
  ⟨⟨-16*a*(a^2 + b^2 + 3*c^2 + 3*d^2), -16*b*(a^2 + b^2 + 3*c^2 + 3*d^2), 0, 0⟩,
    ⟨0, 0, -16*c*(3*a^2 + 3*b^2 + c^2 + d^2), 16*d*(3*a^2 + 3*b^2 + c^2 + d^2)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- What is laid on the rising pattern after six records there and back. -/
def thereBackLaid6 (a b c d : ℤ) : Headings6 :=
  ⟨⟨-32*a*(a^2 + b^2 + c^2 + d^2), -32*b*(a^2 + b^2 + c^2 + d^2), 0, 0⟩,
    ⟨0, 0, -32*c*(a^2 + b^2 + c^2 + d^2), 32*d*(a^2 + b^2 + c^2 + d^2)⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

end APFPaper6.TurnRule3
