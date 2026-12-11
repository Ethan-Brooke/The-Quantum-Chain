/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_LineWorld
title: A supplied order of records on a line of contexts, in which a later record is at most as many contexts away as it is records later
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 9a57b747ad1e644a7a0776a694fd825ac67512b59f48394100216f4f0a8a5fb8), kept in Old/ as
 Def_APFPaper6_LineWorld_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
 ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON: it imports Mathlib only. Its code uses no declared form of an input and
 none of B03 or B05.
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
source: the author, 2026-11-18 23:14 PST: "time is realted to the speed of light ... its an artifact of the
 refresh rate of distinction". This is that sentence taken literally as data: each context makes its records
 one after another, and a way carries from one context to the next in one record.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. This seat's
 choices: the contexts stand on a line and are numbered by the whole numbers; every context makes records
 at one rate; one context a record is the most a way carries. The rate is put in by hand and is the thing
 the author's idea would have to explain.
statement: a LineRecord is a pair: which record of its context it is (count), and which context (ctx). One
 is before another when the second is at most as many contexts away, in either direction, as it is records
 later. toTwoWay sends a record to the pair (count plus ctx, count minus ctx). interval is the square of the
 records later minus the square of the contexts away.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.LineWorld

/-- A record on a line of contexts: which record of its context, and which context. -/
@[ext] structure LineRecord where
  /-- Which record of its context it is. -/
  count : ℤ
  /-- Which context it is a record of. -/
  ctx : ℤ

/-- One record is before another when the second is at most as many contexts away, in either
direction, as it is records later. -/
instance : PartialOrder LineRecord where
  le a b := a.ctx - b.ctx ≤ b.count - a.count ∧ b.ctx - a.ctx ≤ b.count - a.count
  le_refl a := by constructor <;> omega
  le_trans a b c h1 h2 := by
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    constructor <;> omega
  le_antisymm a b h1 h2 := by
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    apply LineRecord.ext <;> omega

/-- The two ways of the line: records later plus contexts along, and records later minus contexts
along. -/
def toTwoWay (r : LineRecord) : ℤ × ℤ := (r.count + r.ctx, r.count - r.ctx)

/-- The square of the records later minus the square of the contexts away. -/
def interval (x y : LineRecord) : ℤ := (y.count - x.count) ^ 2 - (y.ctx - x.ctx) ^ 2

end APFPaper6.LineWorld
