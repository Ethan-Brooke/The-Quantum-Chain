/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TheKeptRule3
title: Data for the turn rule with three directions whose signs are set by going back: the number of a corner with every corner reversed, its pair total, a corner's number taken a whole number of times, and the table times its mirror for that
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 dc5ad11b3700d05b98d674c1383112214be01af5868462fd929fa8696b98011f), kept in Old/ as
 Def_APFPaper6_TheKeptRule3_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 3 modules of the two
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
source: the author, 2026-11-19 11:32 HST: "I rule yes, let’s get this corrected, get it into lean and
 discuss implications and next steps both to preserve work and to continue the research"
 (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19).
 Def_APFPaper6_PairsOfWays3 (pass 63), whose headings, numbers and sums are used.
standing: SUPPLIED. Bare data. It meets no declared form. The rule of pass 61 is not changed or removed by
 this file. That a number has four whole parts multiplied as quaternions are, and that later corners
 multiply on the left, are this seat's choices as in pass 61.
statement: cornerNumR r h b is the number for going from the heading h to the heading b when a corner's
 number is taken r times: one for straight on, r times (one and the corner's axis) for a corner, nothing
 for turning straight back. cornerNumK is that with r minus one: every corner reversed. pairTotal3K is
 the pair total of pass 63 with cornerNumK. gram3R r h g is the table times its mirror at the headings h
 and g: over every heading d, the mirror of the number from h to d times the number from g to d.
-/
import Definitions.Def_APFPaper6_PairsOfWays3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The number for going from the heading `h` to the heading `b`, a corner's number taken `r` times. -/
def cornerNumR (r : ℤ) (h b : Heading) : Num4 :=
  if dot (headVec h) (headVec b) = 0 then along r r (cross (headVec h) (headVec b)) else cornerNum h b

/-- The same with every corner reversed: the rule whose signs are set by going back. -/
def cornerNumK (h b : Heading) : Num4 := cornerNumR (-1) h b

/-- The pair total of pass 63 under the rule kept here. -/
def pairTotal3K : ℕ → (V3 → Heading → ℤ) → V3 → V3 → Heading → Heading → Num4
  | 0, f, a, b, h, g => if h = g ∧ a = b then ⟨f a h, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | t + 1, f, a, b, h, g =>
    sum6 (fun m => sum6 (fun n =>
      qmul (qmul (qconj (cornerNumK h m)) (pairTotal3K t f (stepTo3 a m) (stepTo3 b n) m n))
        (cornerNumK g n)))

/-- The table times its mirror, at two headings, with a corner's number taken `r` times. -/
def gram3R (r : ℤ) (h g : Heading) : Num4 :=
  sum6 (fun d => qmul (qconj (cornerNumR r h d)) (cornerNumR r g d))

end APFPaper6.TurnRule3
