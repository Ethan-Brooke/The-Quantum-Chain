/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TurnRule3Headings
title: The turn rule with three directions of space, with the six headings named: the heading as one of six, its direction, the cross product of two directions, and the total of a quantity over all the ways of a given length from a place with a heading
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 f84818ecefc9d0c53f1b25487dfaccd19fa4be1470d22706cf8ec3741a336b4c), kept in Old/ as
 Def_APFPaper6_TurnRule3Headings_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
source: the author, 2026-11-19 07:40 HST (09:40 by his clock): "proceed", to this seat's "Next I would type the
 three-direction rate". Def_APFPaper6_TurnRule3 (pass 61), whose rule this is: straight on leaves a way's
 number as it is; a corner multiplies it, on the right, by the eighth turn about the corner's axis; no way
 turns straight back. There the heading was carried as a frame of three directions. Here the six headings
 are named and each corner's axis is written out. That the two definitions give the same totals is NOT
 typed. The cases below were written out by a script from the rule.
standing: SUPPLIED. Bare data. It meets no declared form. A way's number has four whole parts multiplied as
 quaternions are; that is this seat's choice and is not ruled.
statement: Heading is one of six: along or against each of three directions. headVec is its direction.
 cross is the usual cross product. turnTotal6 t f a h is the total, over every way of t records from the
 place a with heading h, of the way's number times f at its end.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One of the six headings. -/
inductive Heading where
  | px
  | mx
  | py
  | my
  | pz
  | mz

/-- The direction of a heading. -/
def headVec : Heading → V3
  | .px => ⟨1, 0, 0⟩
  | .mx => ⟨-1, 0, 0⟩
  | .py => ⟨0, 1, 0⟩
  | .my => ⟨0, -1, 0⟩
  | .pz => ⟨0, 0, 1⟩
  | .mz => ⟨0, 0, -1⟩

def cross (a b : V3) : V3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- The total over the ways of `t` records from `a` with heading `h`. -/
def turnTotal6 : ℕ → (V3 → ℤ) → V3 → Heading → Num4
  | 0, f, a, _ => ⟨f a, 0, 0, 0⟩
  | t + 1, f, a, .px =>
    plus5 (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 0, 1, 0⟩)
  | t + 1, f, a, .mx =>
    plus5 (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 0, -1, 0⟩)
  | t + 1, f, a, .py =>
    plus5 (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, 1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, -1, 0, 0⟩)
  | t + 1, f, a, .my =>
    plus5 (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 0, 1⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 0, -1⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz) ⟨1, -1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz) ⟨1, 1, 0, 0⟩)
  | t + 1, f, a, .pz =>
    plus5 (turnTotal6 t f ⟨a.x, a.y, a.z + 1⟩ .pz)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, -1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, 1, 0, 0⟩)
  | t + 1, f, a, .mz =>
    plus5 (turnTotal6 t f ⟨a.x, a.y, a.z - 1⟩ .mz)
      (qmul (turnTotal6 t f ⟨a.x + 1, a.y, a.z⟩ .px) ⟨1, 0, -1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x - 1, a.y, a.z⟩ .mx) ⟨1, 0, 1, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y + 1, a.z⟩ .py) ⟨1, 1, 0, 0⟩)
      (qmul (turnTotal6 t f ⟨a.x, a.y - 1, a.z⟩ .my) ⟨1, -1, 0, 0⟩)

end APFPaper6.TurnRule3
