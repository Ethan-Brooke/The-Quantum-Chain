/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_LongWaves
title: Data for the stripe law with two directions: patterns of numbers over the four headings scaled and laid together, the long-wave patterns and their directions, the weight, the flow, the pair number and the place number of a pattern, one record of the turn rule on a pattern at every place, and a ramp
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 b160e7daa37c2ae2e62bc6bff5632d688461f400f06055398e1e8d33cf3651b9), kept in Old/ as
 Def_APFPaper6_LongWaves_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
source: the author, 2026-11-19 10:06 HST: "Prove it in lean", to this seat's "The stripe law is still machine-run.
 Next I would try to prove it in Lean, starting with the head-on case." His ruling of 09:56 HST, recorded
 by this seat: two ways meet only when they arrive at the same place with the same heading. Def_APFPaper6_TurnRule
 (pass 60: Headings, tableStep, gmul). Def_APFPaper6_PairsOfWays (pass 63: gconj).
standing: SUPPLIED. Bare data. It meets no declared form. hpair and hweight follow the ruling of 09:56 HST:
 only numbers at the same heading are multiplied together. That what is counted is the weight (the sum
 squared) is this seat's reading and is not ruled.
statement: hscale c x multiplies each heading's number by the whole number c; hadd lays two patterns
 together. headingTimes p x multiplies each heading's number by how far one hop with that heading goes
 along p. wave a b is the pattern with (2a, 0) heading east, (a+b, a+b) north, (0, 2b) west and
 (a-b, -(a-b)) south; waveDir a b is (a squared less b squared, twice a b). hweight is the sum of the
 squares of the eight parts. hflow is the weight heading east less that heading west, and north less
 south. hpair x y adds, over the four headings, the mirror of x's number times y's. hsum adds the four
 numbers: the number at a place if headings did not count. fieldStep is one record of the turn rule on a
 pattern at every place: the table of pass 60, then one hop along the new heading. ramp a b β x is
 wave a b with strength β and eight times the reading of x along waveDir a b, and a fixed correction.
 startField is one way at the start heading east. boxSum r F adds F over the places no more than r hops
 along each axis from the start.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- A number at each heading, each multiplied by the whole number `c`. -/
def hscale (c : ℤ) (x : Headings) : Headings :=
  ⟨(c * x.east.1, c * x.east.2), (c * x.north.1, c * x.north.2), (c * x.west.1, c * x.west.2),
    (c * x.south.1, c * x.south.2)⟩

/-- Two patterns laid together: heading by heading, the numbers added. -/
def hadd (x y : Headings) : Headings :=
  ⟨(x.east.1 + y.east.1, x.east.2 + y.east.2), (x.north.1 + y.north.1, x.north.2 + y.north.2),
    (x.west.1 + y.west.1, x.west.2 + y.west.2), (x.south.1 + y.south.1, x.south.2 + y.south.2)⟩

/-- Each heading's number multiplied by how far one hop with that heading goes along `p`. -/
def headingTimes (p : ℤ × ℤ) (x : Headings) : Headings :=
  ⟨(p.1 * x.east.1, p.1 * x.east.2), (p.2 * x.north.1, p.2 * x.north.2),
    (-p.1 * x.west.1, -p.1 * x.west.2), (-p.2 * x.south.1, -p.2 * x.south.2)⟩

/-- The long-wave pattern with the two whole numbers `a` and `b`. -/
def wave (a b : ℤ) : Headings := ⟨(2 * a, 0), (a + b, a + b), (0, 2 * b), (a - b, -(a - b))⟩

/-- The direction of the pattern `wave a b`: the pair `(a, b)` multiplied by itself. -/
def waveDir (a b : ℤ) : ℤ × ℤ := (a ^ 2 - b ^ 2, 2 * a * b)

/-- The weight of a pattern: each heading's number squared, and the four added. -/
def hweight (x : Headings) : ℤ :=
  x.east.1 ^ 2 + x.east.2 ^ 2 + (x.north.1 ^ 2 + x.north.2 ^ 2) + (x.west.1 ^ 2 + x.west.2 ^ 2) +
    (x.south.1 ^ 2 + x.south.2 ^ 2)

/-- The flow of a pattern: the weight heading east less the weight heading west, and the weight heading
north less the weight heading south. -/
def hflow (x : Headings) : ℤ × ℤ :=
  (x.east.1 ^ 2 + x.east.2 ^ 2 - (x.west.1 ^ 2 + x.west.2 ^ 2),
    x.north.1 ^ 2 + x.north.2 ^ 2 - (x.south.1 ^ 2 + x.south.2 ^ 2))

/-- The pair number of two patterns when only numbers at the same heading meet: at each heading the
mirror of the first number times the second, and the four added. -/
def hpair (x y : Headings) : ℤ × ℤ :=
  ((gmul (gconj x.east) y.east).1 + (gmul (gconj x.north) y.north).1 + (gmul (gconj x.west) y.west).1 +
      (gmul (gconj x.south) y.south).1,
    (gmul (gconj x.east) y.east).2 + (gmul (gconj x.north) y.north).2 + (gmul (gconj x.west) y.west).2 +
      (gmul (gconj x.south) y.south).2)

/-- The four numbers of a pattern added: the number at a place if headings did not count. -/
def hsum (x : Headings) : ℤ × ℤ :=
  (x.east.1 + x.north.1 + x.west.1 + x.south.1, x.east.2 + x.north.2 + x.west.2 + x.south.2)

/-- One record of the turn rule on a pattern at every place: each way turns or goes straight on, and
hops along its new heading. -/
def fieldStep (ψ : ℤ × ℤ → Headings) (x : ℤ × ℤ) : Headings :=
  ⟨(tableStep (1, 1) (ψ (x.1 - 1, x.2))).east, (tableStep (1, 1) (ψ (x.1, x.2 - 1))).north,
    (tableStep (1, 1) (ψ (x.1 + 1, x.2))).west, (tableStep (1, 1) (ψ (x.1, x.2 + 1))).south⟩

/-- A ramp: the pattern `wave a b` with a strength that rises along the pattern's direction, eight for
each unit of the direction, from the level `β`, with a fixed correction. -/
def ramp (a b β : ℤ) (x : ℤ × ℤ) : Headings :=
  hadd
    (hscale (β + 8 * ((waveDir a b).1 * x.1 + (waveDir a b).2 * x.2) + 3 * (a ^ 2 + b ^ 2)) (wave a b))
    (hscale (-6) (headingTimes (waveDir a b) (wave a b)))

/-- One way at the start, heading east, with the number one. -/
def startField (x : ℤ × ℤ) : Headings :=
  if x = (0, 0) then ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩ else ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩

/-- The sum of a quantity over the places no more than `r` hops along each axis from the start. -/
def boxSum (r : ℕ) (F : ℤ × ℤ → ℤ) : ℤ :=
  ((List.range (2 * r + 1)).map
    (fun (i : ℕ) =>
      ((List.range (2 * r + 1)).map (fun (j : ℕ) => F ((i : ℤ) - (r : ℤ), (j : ℤ) - (r : ℤ)))).sum)).sum

end APFPaper6.TurnRule
