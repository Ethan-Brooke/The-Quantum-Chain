/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TurnRule
title: Data for the rule by which ways on a square grid cancel: the number of a way as a pair of whole numbers, the product of two such numbers, the table that carries the numbers at the four headings through one record when a corner multiplies by a given number, and the total of a quantity over all the ways of a given length under the eighth-turn rule
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 666efbc13365b0976bb869b4f115df6ab4ba7fdab8523d26ca16f56dcfac361b), kept in Old/ as
 Def_APFPaper6_TurnRule_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES ARE
 NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: the author, 2026-11-19 06:46 HST (08:46 by his clock): "get the canceling rule". The author's ruling
 of 2026-11-19 05:17 HST as recorded by the other seat
 (RULING_a_way_taken_once_fully_round_counts_as_its_reverse_where_two_ways_meet_2026-11-19): "Where two
 ways meet, a way that has carried what is held once fully round counts as the reverse of the same way
 that has not"; standing there: a named reading of the K layer, not an input; scope: two ways with the
 same ends that keep no record. The other seat's whole-number arithmetic of ways, read as memos and not
 imported: a collection of ways has two parts and a weight, the sum of their squares (pass 137); "One
 eighth on among ways is a quarter turn of the profile, doubled"; "Four holds bring the profile back and
 carry the ways to their reverse" (pass 140); two ways with the same ends differ by a round trip (pass
 135). Def_APFPaper6_SignedWays (pass 59: a stand-in rule, not derived).
standing: SUPPLIED. Bare data. It meets no declared form. The one reading this seat adds, and nothing on
 file gives: on a grid, what a way holds between records includes its heading, so a corner of the way is
 a quarter turn of what it holds.
statement: gmul is the product of two pairs taken as numbers of ways (first parts multiplied less second
 parts multiplied; the two cross products added). Headings holds a number at each of the four headings.
 tableStep w x carries x through one record: at each heading, the number already at that heading, plus w
 times the number at the heading a left corner comes from, plus the mirror of w times the number at the
 heading a right corner comes from; nothing from the heading behind. twoPlusThree y x is twice y and
 three times x. turnTotal t f a h is the total, over every way of t records from the place a with heading
 h, of the way's number times f at its end, where going straight on multiplies the number by one, a left
 corner by (1, 1), a right corner by (1, -1), and no way turns straight back.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The product of two numbers of ways. -/
def gmul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- A number at each of the four headings. -/
@[ext] structure Headings where
  east : ℤ × ℤ
  north : ℤ × ℤ
  west : ℤ × ℤ
  south : ℤ × ℤ

/-- One record of the turn table, when a left corner multiplies by `w` and a right corner by its mirror. -/
def tableStep (w : ℤ × ℤ) (x : Headings) : Headings where
  east := (x.east.1 + (gmul w x.south).1 + (gmul (w.1, -w.2) x.north).1,
    x.east.2 + (gmul w x.south).2 + (gmul (w.1, -w.2) x.north).2)
  north := (x.north.1 + (gmul w x.east).1 + (gmul (w.1, -w.2) x.west).1,
    x.north.2 + (gmul w x.east).2 + (gmul (w.1, -w.2) x.west).2)
  west := (x.west.1 + (gmul w x.north).1 + (gmul (w.1, -w.2) x.south).1,
    x.west.2 + (gmul w x.north).2 + (gmul (w.1, -w.2) x.south).2)
  south := (x.south.1 + (gmul w x.west).1 + (gmul (w.1, -w.2) x.east).1,
    x.south.2 + (gmul w x.west).2 + (gmul (w.1, -w.2) x.east).2)

/-- Twice `y` and three times `x`. -/
def twoPlusThree (y x : ℤ × ℤ) : ℤ × ℤ := (2 * y.1 + 3 * x.1, 2 * y.2 + 3 * x.2)

/-- The total over the ways of `t` records from `a` with heading `h`, under the eighth-turn rule. -/
def turnTotal : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, f, a, _ => (f a, 0)
  | t + 1, f, a, h =>
    ((turnTotal t f (a.1 + h.1, a.2 + h.2) h).1 +
        ((turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).1 -
          (turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).2) +
        ((turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).1 +
          (turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).2),
      (turnTotal t f (a.1 + h.1, a.2 + h.2) h).2 +
        ((turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).1 +
          (turnTotal t f (a.1 - h.2, a.2 + h.1) (-h.2, h.1)).2) +
        ((turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).2 -
          (turnTotal t f (a.1 + h.2, a.2 - h.1) (h.2, -h.1)).1))

end APFPaper6.TurnRule
