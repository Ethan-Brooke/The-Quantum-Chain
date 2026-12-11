/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TurnRule3
title: Data for the turn rule with three directions of space: a way's number with four whole parts, the product of two such numbers, the number that stands for a turn about an axis, the table that carries the numbers at the six headings through one record, and the total of a quantity over all the ways of a given length
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 f8c2e9409cf2bd0a55f227fc367ffdc67bce3dd272e4a055cfb0e57d61cd6808), kept in Old/ as
 Def_APFPaper6_TurnRule3_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
source: the author, 2026-11-19 07:30 HST (09:30 by his clock): "yes", to this seat's question "is a corner
 of a way a quarter turn of what it holds?" (RULING_a_corner_of_a_way_is_a_quarter_turn_of_what_it_holds_2026-11-19,
 this seat's record). The author's ruling of 05:17 HST (once fully round is the reverse where two ways
 meet), recorded by the other seat. Def_APFPaper6_TurnRule (pass 60: the rule with two directions).
standing: SUPPLIED. Bare data. It meets no declared form. With three directions a corner is a quarter turn
 about an axis, and turns about different axes do not change places, so a pair of whole numbers is not
 enough. This seat's choice: four whole parts multiplied as quaternions are. That such numbers are what a
 way carries is not ruled.
statement: V3 is a place or a direction, three whole numbers. Num4 is a way's number, four whole parts.
 dot is the usual product of two directions. qmul is the product of two numbers. along a b n is the
 number with first part a and the other three b times n; along 1 1 n stands for an eighth turn about n.
 weight is the sum of the four squares. plus5 adds five numbers. Headings6 holds a number at each of the
 six headings; tableStep3 carries it through one record: at each heading, the number already there, plus,
 from each of the four headings at a corner to it, the eighth turn about the corner's axis times the
 number there; nothing from the heading behind. fourPlusFive y x is four times y and five times x.
 turnTotal3 t f a h u v is the total, over every way of t records from the place a with heading h (u and
 v being the two other directions, in order), of the way's number times f at its end.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A place or a direction. -/
@[ext] structure V3 where
  x : ℤ
  y : ℤ
  z : ℤ

/-- A way's number: four whole parts. -/
@[ext] structure Num4 where
  r : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def dot (a b : V3) : ℤ := a.x * b.x + a.y * b.y + a.z * b.z

/-- The product of two numbers of ways. -/
def qmul (p q : Num4) : Num4 :=
  ⟨p.r * q.r - p.x * q.x - p.y * q.y - p.z * q.z,
    p.r * q.x + p.x * q.r + p.y * q.z - p.z * q.y,
    p.r * q.y - p.x * q.z + p.y * q.r + p.z * q.x,
    p.r * q.z + p.x * q.y - p.y * q.x + p.z * q.r⟩

/-- The number with first part `a` and the other three `b` times `n`. -/
def along (a b : ℤ) (n : V3) : Num4 := ⟨a, b * n.x, b * n.y, b * n.z⟩

def weight (q : Num4) : ℤ := q.r ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2

def plus5 (a b c d e : Num4) : Num4 :=
  ⟨a.r + b.r + c.r + d.r + e.r, a.x + b.x + c.x + d.x + e.x, a.y + b.y + c.y + d.y + e.y,
    a.z + b.z + c.z + d.z + e.z⟩

/-- A number at each of the six headings. -/
@[ext] structure Headings6 where
  px : Num4
  mx : Num4
  py : Num4
  my : Num4
  pz : Num4
  mz : Num4

/-- One record of the turn table with three directions of space. -/
def tableStep3 (x : Headings6) : Headings6 where
  px := plus5 x.px (qmul (⟨1, 0, 0, -1⟩ : Num4) x.py) (qmul (⟨1, 0, 0, 1⟩ : Num4) x.my) (qmul (⟨1, 0, 1, 0⟩ : Num4) x.pz) (qmul (⟨1, 0, -1, 0⟩ : Num4) x.mz)
  mx := plus5 x.mx (qmul (⟨1, 0, 0, 1⟩ : Num4) x.py) (qmul (⟨1, 0, 0, -1⟩ : Num4) x.my) (qmul (⟨1, 0, -1, 0⟩ : Num4) x.pz) (qmul (⟨1, 0, 1, 0⟩ : Num4) x.mz)
  py := plus5 x.py (qmul (⟨1, 0, 0, 1⟩ : Num4) x.px) (qmul (⟨1, 0, 0, -1⟩ : Num4) x.mx) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.pz) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.mz)
  my := plus5 x.my (qmul (⟨1, 0, 0, -1⟩ : Num4) x.px) (qmul (⟨1, 0, 0, 1⟩ : Num4) x.mx) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.pz) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.mz)
  pz := plus5 x.pz (qmul (⟨1, 0, -1, 0⟩ : Num4) x.px) (qmul (⟨1, 0, 1, 0⟩ : Num4) x.mx) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.py) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.my)
  mz := plus5 x.mz (qmul (⟨1, 0, 1, 0⟩ : Num4) x.px) (qmul (⟨1, 0, -1, 0⟩ : Num4) x.mx) (qmul (⟨1, -1, 0, 0⟩ : Num4) x.py) (qmul (⟨1, 1, 0, 0⟩ : Num4) x.my)

/-- Four times `y` and five times `x`. -/
def fourPlusFive (y x : Num4) : Num4 :=
  ⟨4 * y.r + 5 * x.r, 4 * y.x + 5 * x.x, 4 * y.y + 5 * x.y, 4 * y.z + 5 * x.z⟩

/-- The total over the ways of `t` records from `a` with heading `h`, the other two directions `u`, `v`. -/
def turnTotal3 : ℕ → (V3 → ℤ) → V3 → V3 → V3 → V3 → Num4
  | 0, f, a, _, _, _ => ⟨f a, 0, 0, 0⟩
  | t + 1, f, a, h, u, v =>
    plus5 (turnTotal3 t f ⟨a.x + h.x, a.y + h.y, a.z + h.z⟩ h u v)
      (qmul (turnTotal3 t f ⟨a.x + u.x, a.y + u.y, a.z + u.z⟩ u ⟨-h.x, -h.y, -h.z⟩ v) (along 1 1 v))
      (qmul (turnTotal3 t f ⟨a.x - u.x, a.y - u.y, a.z - u.z⟩ ⟨-u.x, -u.y, -u.z⟩ h v) (along 1 (-1) v))
      (qmul (turnTotal3 t f ⟨a.x + v.x, a.y + v.y, a.z + v.z⟩ v u ⟨-h.x, -h.y, -h.z⟩) (along 1 (-1) u))
      (qmul (turnTotal3 t f ⟨a.x - v.x, a.y - v.y, a.z - v.z⟩ ⟨-v.x, -v.y, -v.z⟩ u h) (along 1 1 u))

end APFPaper6.TurnRule3
