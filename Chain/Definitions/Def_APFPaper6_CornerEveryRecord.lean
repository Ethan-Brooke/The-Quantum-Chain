/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_CornerEveryRecord
title: Data for a turn rule in which a way never goes straight on: with two directions a corner at every record, with three a corner onto the next axis in turn, the corners carrying the numbers of passes 60 and 61
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 c4df3cdb902343ed96f8bb6227ba7def3b1471e109a091c031c370e19e676702), kept in Old/ as
 Def_APFPaper6_CornerEveryRecord_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 6 modules of the two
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
source: the author, 2026-11-19 11:53 HST (13:53 by his clock): "proceed", to this seat's "I'll start on 1
 unless you point me elsewhere" (the four patterns that no longer fade with three directions).
 Def_APFPaper6_PairsOfWays and Def_APFPaper6_PairsOfWays3 (pass 63), whose headings, numbers and sums
 are used; Def_APFPaper6_LongWaves (pass 65), for the pair number of two patterns.
standing: SUPPLIED, and NOT ADOPTED. Bare data for a rule set beside the rule kept by the ruling of 11:32
 HST, to compare the two. It meets no declared form. No rule on file is changed by it.
statement: With two directions: sum2 adds over the two corners. pairTotalC is the pair total of pass 63
 when a way takes a corner at every record, left times (1, 1) or right times (1, -1), and never goes
 straight on. tableStepC is one record of that on a pattern at a place. With three directions: axisOf is
 the axis a heading lies along. cornerNumN h b is the number of pass 61 for the corner from h to b when b
 lies along the axis next after that of h, taking the three axes in turn, and nothing otherwise.
 pairTotal3N is the pair total of pass 63 with those numbers.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Definitions.Def_APFPaper6_PairsOfWays3
import Definitions.Def_APFPaper6_LongWaves

set_option autoImplicit false
namespace APFPaper6.TurnRule

/-- The sum of a quantity over the two corners. -/
def sum2 (F : Move → ℤ × ℤ) : ℤ × ℤ :=
  ((F .left).1 + (F .right).1, (F .left).2 + (F .right).2)

/-- The pair total when a way takes a corner at every record. -/
def pairTotalC : ℕ → (ℤ × ℤ → Dir4 → ℤ) → ℤ × ℤ → ℤ × ℤ → Dir4 → Dir4 → ℤ × ℤ
  | 0, f, a, b, h, g => if h = g ∧ a = b then (f a h, 0) else (0, 0)
  | t + 1, f, a, b, h, g =>
    sum2 (fun m => sum2 (fun n =>
      gmul (gmul (gconj (moveNum m)) (moveNum n))
        (pairTotalC t f (stepTo a (moveDir m h)) (stepTo b (moveDir n g)) (moveDir m h) (moveDir n g))))

/-- One record of that rule on a pattern at a place: each heading gets the number of the heading a left
corner comes from times (1, 1), and of the heading a right corner comes from times (1, -1). -/
def tableStepC (x : Headings) : Headings where
  east := ((gmul (1, 1) x.south).1 + (gmul (1, -1) x.north).1,
    (gmul (1, 1) x.south).2 + (gmul (1, -1) x.north).2)
  north := ((gmul (1, 1) x.east).1 + (gmul (1, -1) x.west).1,
    (gmul (1, 1) x.east).2 + (gmul (1, -1) x.west).2)
  west := ((gmul (1, 1) x.north).1 + (gmul (1, -1) x.south).1,
    (gmul (1, 1) x.north).2 + (gmul (1, -1) x.south).2)
  south := ((gmul (1, 1) x.west).1 + (gmul (1, -1) x.east).1,
    (gmul (1, 1) x.west).2 + (gmul (1, -1) x.east).2)

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

/-- The axis a heading lies along: nought, one or two. -/
def axisOf : Heading → ℕ
  | .px => 0
  | .mx => 0
  | .py => 1
  | .my => 1
  | .pz => 2
  | .mz => 2

/-- The number for the corner from `h` to `b` when `b` lies along the next axis in turn; else nothing. -/
def cornerNumN (h b : Heading) : Num4 :=
  if axisOf b = (axisOf h + 1) % 3 then cornerNum h b else ⟨0, 0, 0, 0⟩

/-- The pair total when a way takes a corner onto the next axis at every record. -/
def pairTotal3N : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumN h m)) (pairTotal3N t f (stepTo3 a m) (stepTo3 b n) m n))
        (cornerNumN g n)))

end APFPaper6.TurnRule3
