/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PairsOfWays
title: Data for pairs of ways under the turn rule with two directions: the four headings named, the three moves of a way and their numbers, the mirror of a number, the total over ways with the headings named, and the pair total over two ways that end at the same place with the same heading
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 bd894d5f7c335bcb373413c6a95c2b209ce7c0da4745ad2c0638992db5108847), kept in Old/ as
 Def_APFPaper6_PairsOfWays_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 1 module of the two seats
 and the repository. None of them is a declared-input module (a module named Def_APF_B.._DeclaredInput..), so
 its code uses no declared form of an input and none of B03 or B05.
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
source: the author, 2026-11-19 08:06 HST (10:06 by his clock): "proceed", to this seat's "The next step is
 still typing that the two forms of the three-direction rule agree, then the weight's spread."
 Def_APFPaper6_TurnRule (pass 60: the rule with two directions, whose gmul and turnTotal are used).
 The other seat's memos on its passes 137 and 141 (the pair count of ways), by their statements; its Lean
 was not available to this seat and nothing here is compared with it.
standing: SUPPLIED. Bare data. It meets no declared form. That the weight where ways meet is this pair
 total is this seat's reading: the weight at an end is the sum of the squares of the two parts of the
 total of the numbers of the ways that end there, and added over the ends that is the pair total of a
 start with itself. That reading is not typed, since no sum over places is defined here. That two ways
 meet only when they end at the same place with the same heading is this seat's choice.
statement: Dir4 is one of four headings; dirVec its direction. Move is straight, left or right; moveDir
 the heading after a move; moveNum the number a move multiplies by: one, (1, 1), (1, -1). gconj is the
 mirror of a number. stepTo is the place one hop on. sum3 adds over the three moves. rowSign is plus one
 for east and west and minus one for north and south. turnTotalD t f a d is the total over the ways of
 t records from the place a with heading d, of the way's number times f at its end. pairTotal t f a b h g
 is the total, over every way of t records from a with heading h and every way of t records from b with
 heading g that end at the same place with the same heading, of the mirror of the first way's number
 times the second way's number times f at that end.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- One of the four headings on a grid with two directions. -/
inductive Dir4 where
  | east
  | north
  | west
  | south
  deriving DecidableEq

def dirVec : Dir4 → ℤ × ℤ
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)
  | .south => (0, -1)

/-- What a way does at a record: go straight on, or take a corner to the left or to the right. -/
inductive Move where
  | straight
  | left
  | right

/-- The heading after a move. -/
def moveDir : Move → Dir4 → Dir4
  | .straight, d => d
  | .left, .east => .north
  | .left, .north => .west
  | .left, .west => .south
  | .left, .south => .east
  | .right, .east => .south
  | .right, .north => .east
  | .right, .west => .north
  | .right, .south => .west

/-- The number a move multiplies a way's number by. -/
def moveNum : Move → ℤ × ℤ
  | .straight => (1, 0)
  | .left => (1, 1)
  | .right => (1, -1)

/-- The mirror of a number. -/
def gconj (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

/-- The place one hop on along a heading. -/
def stepTo (a : ℤ × ℤ) (d : Dir4) : ℤ × ℤ := (a.1 + (dirVec d).1, a.2 + (dirVec d).2)

/-- The sum of a quantity over the three moves. -/
def sum3 (F : Move → ℤ × ℤ) : ℤ × ℤ :=
  ((F .straight).1 + (F .left).1 + (F .right).1, (F .straight).2 + (F .left).2 + (F .right).2)

/-- Plus one for a heading along the rows, minus one for a heading along the columns. -/
def rowSign : Dir4 → ℤ
  | .east => 1
  | .north => -1
  | .west => 1
  | .south => -1

/-- The total over the ways of `t` records from `a` with heading `d`, headings named. -/
def turnTotalD : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → Dir4 → ℤ × ℤ
  | 0, f, a, _ => (f a, 0)
  | t + 1, f, a, d =>
    sum3 (fun m => gmul (turnTotalD t f (stepTo a (moveDir m d)) (moveDir m d)) (moveNum m))

/-- The pair total: over every way of `t` records from `a` with heading `h` and every way of `t` records
from `b` with heading `g` that end at the same place with the same heading, the mirror of the first
way's number times the second way's number times `f` at that end. -/
def pairTotal : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, h, g => if h = g ∧ a = b then (f a h, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum3 (fun m => sum3 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotal t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

end APFPaper6.TurnRule
