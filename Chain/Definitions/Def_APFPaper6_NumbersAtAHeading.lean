/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_NumbersAtAHeading
title: Data for the choice of which ways meet, with two directions: the four lines of numbers an eighth of a turn apart, the total over ways read at the end's place and heading, and the pair total when two ways meet at a place whatever their headings
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 27095910c6b4b4f6b1d269a7d0a43a55952f1108a8ebfe783e78d5a6bbfb8639), kept in Old/ as
 Def_APFPaper6_NumbersAtAHeading_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 2 modules of the two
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
source: the author, 2026-11-19 09:12 HST (11:12 by his clock): "tee up the choice", the choice being this
 seat's question of 08:38 HST: "Do two ways that reach the same place with different headings meet, or only
 ways with the same heading?" Def_APFPaper6_PairsOfWays (pass 63), Def_APFPaper6_TurnRule (pass 60).
standing: SUPPLIED. Bare data. It meets no declared form. Which ways meet is not ruled; both pair totals
 are defined so that the two answers can be set side by side.
statement: headingIndex counts the four headings round to the left from east. lineIndex s e is the number
 of quarter turns to the left that carry heading s to heading e. OnLine k z says the number z lies on
 line k: no second part, equal parts, no first part, or opposite parts; the four lines are an eighth of a
 turn apart. turnTotalH t f a d is the total over the ways of t records from the place a with heading d,
 of the way's number times f read at the end's place and heading. pairTotalPlace t f a b h g is the pair
 total of pass 63 with one change: two ways meet when they end at the same place, whatever their headings.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The four headings counted round to the left from east. -/
def headingIndex : Dir4 → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

/-- How many quarter turns to the left carry the heading `s` to the heading `e`. -/
def lineIndex (s e : Dir4) : ℕ := (headingIndex e + 4 - headingIndex s) % 4

/-- The four lines of numbers, an eighth of a turn apart: line 0 holds the numbers with no second part,
line 1 those with equal parts, line 2 those with no first part, line 3 those with opposite parts. -/
def OnLine (k : ℕ) (z : ℤ × ℤ) : Prop :=
  if k = 0 then z.2 = 0 else if k = 1 then z.1 = z.2 else if k = 2 then z.1 = 0 else z.1 = -z.2

/-- The total over the ways of `t` records from `a` with heading `d`, of the way's number times a
quantity read at the end's place and heading. -/
def turnTotalH : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → Dir4 → ℤ × ℤ
  | 0, f, a, d => (f a d, 0)
  | t + 1, f, a, d =>
    sum3 (fun m => gmul (turnTotalH t f (stepTo a (moveDir m d)) (moveDir m d)) (moveNum m))

/-- The pair total when two ways meet at the same place whatever their headings. -/
def pairTotalPlace : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, _, _ => if a = b then (f a, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum3 (fun m => sum3 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotalPlace t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

end APFPaper6.TurnRule
