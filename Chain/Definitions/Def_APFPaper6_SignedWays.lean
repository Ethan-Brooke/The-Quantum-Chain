/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_SignedWays
title: A supplied rule in which ways cancel, on a line, a square grid and a cubic grid: every record hands on to a neighbour, none waits in place, and what stood two records back enters reversed, once for each direction squared
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 0d3f1188068d75dc67cee8880e8eba4699007b89197041edfe239d9647d67506), kept in Old/ as
 Def_APFPaper6_SignedWays_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
source: the author, 2026-11-19 06:32 HST (08:32 by his clock): "figure this out", to this seat's question
 "Is the cone of light the edge of what can be reached, or a round cone inside it?".
 Def_APFPaper6_WaysOnAGrid (pass 58: ways counted once each spread as the square root of the number of
 steps). The author's ruling of 2026-11-19 05:17 HST as recorded by the other seat: where two ways meet, a
 way taken once fully round counts as its reverse. This file does NOT type that ruling. Its rule is the
 standard second-order scheme for a wave on a grid at the setting where no term waits in place; the
 reversal two records back is put in by hand.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight or from any
 ruling. It is here to test one thing: whether ways that cancel, on a plain grid with neighbours only and
 whole numbers, spread at a rate and round.
statement: signedTotal1, signedTotal2 and signedTotal3 give the total of f against the rule after t
 records from a, in one, two and three directions of space. At no record it is f at a. At one record it
 is the total of f over the neighbours of a. After that it is the total over the neighbours of the value
 one record back, less the value two records back taken once, four times and nine times.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.SignedWays

/-- One direction of space. -/
def signedTotal1 : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a => f (a + 1) + f (a - 1)
  | t + 2, f, a => signedTotal1 (t + 1) f (a + 1) + signedTotal1 (t + 1) f (a - 1) - signedTotal1 t f a

/-- Two directions of space. -/
def signedTotal2 : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a => f (a.1 + 1, a.2) + f (a.1 - 1, a.2) + f (a.1, a.2 + 1) + f (a.1, a.2 - 1)
  | t + 2, f, a =>
    signedTotal2 (t + 1) f (a.1 + 1, a.2) + signedTotal2 (t + 1) f (a.1 - 1, a.2) +
      signedTotal2 (t + 1) f (a.1, a.2 + 1) + signedTotal2 (t + 1) f (a.1, a.2 - 1) -
      4 * signedTotal2 t f a

/-- Three directions of space. -/
def signedTotal3 : ℕ → (ℤ × ℤ × ℤ → ℤ) → ℤ × ℤ × ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a =>
    f (a.1 + 1, a.2.1, a.2.2) + f (a.1 - 1, a.2.1, a.2.2) + f (a.1, a.2.1 + 1, a.2.2) +
      f (a.1, a.2.1 - 1, a.2.2) + f (a.1, a.2.1, a.2.2 + 1) + f (a.1, a.2.1, a.2.2 - 1)
  | t + 2, f, a =>
    signedTotal3 (t + 1) f (a.1 + 1, a.2.1, a.2.2) + signedTotal3 (t + 1) f (a.1 - 1, a.2.1, a.2.2) +
      signedTotal3 (t + 1) f (a.1, a.2.1 + 1, a.2.2) + signedTotal3 (t + 1) f (a.1, a.2.1 - 1, a.2.2) +
      signedTotal3 (t + 1) f (a.1, a.2.1, a.2.2 + 1) + signedTotal3 (t + 1) f (a.1, a.2.1, a.2.2 - 1) -
      9 * signedTotal3 t f a

end APFPaper6.SignedWays
