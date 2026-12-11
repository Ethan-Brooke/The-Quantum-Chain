/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_an_eighth_turn_of_both_ways_is_first_order_on_the_joint
title: On the joint of two ways in the grid world an eighth turn of either way is an operation and a common multiple; an eighth turn of both, taken twice, is a plain multiple of the joint, so the first-order clause holds at every joint; and after both gain a side the pair of two numbers is their product as numbers of ways
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 060b8184a092e4255b96796093b712535435bfffacdb207a7fcbcea741e3f475), kept in Old/ as
 Thm_APFPaper6_an_eighth_turn_of_both_ways_is_first_order_on_the_joint_pre-restating_v189_2026-11-21.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed,
 not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 53 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-18.3. 3 of the 53 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts
 that type a sentence, a reading or a supplied world. This entry does not say that any of them is the form of
 an input.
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
source: CONSULTED FIRST. As listed in
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state.
 Def_APFPaper6_TurnRule (pass 60) for gmul, "The product of two numbers of ways", the multiplication
 the two-direction rule uses along a way.
status: PROVED of the joint of pass 87, in whole numbers. These do not derive the joint: they show the
 first-order condition of the general theorem is met by it. No declared input is consumed.
consumes_inputs: none.
statement:
 - (an_eighth_turn_of_either_way_is_an_operation_and_a_common_multiple) the eighth turn of a way, its
   number plus its quarter turn, as an operation on that way.
 - (an_eighth_turn_of_both_ways_taken_twice_is_a_plain_multiple) the first-order clause with the
   numbers minus four and nought.
 - (after_both_gain_a_side_the_pair_of_two_numbers_is_their_product) the pair of two numbers each
   wholly on the first side is the product gmul of the two.
not claimed: that two things at a place must hold this joint; that a pair of ways is a way with the
 product as its number (a lead); how often. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_the_joint_of_two_ways_meets_what_the_shared_quarter_turn_follows_from
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- An eighth turn of either way is an operation on that way, and a common multiple of the joint. -/
theorem an_eighth_turn_of_either_way_is_an_operation_and_a_common_multiple (J : Joint2) :
    actFirst ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ J = jcmul 1 1 J ∧
      actSecond ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ J = jcmul 1 1 J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, actSecond, opOn, cmul, nadd, jcmul] <;> ring

/-- An eighth turn of both ways, taken twice, is a plain multiple of the joint: the first-order clause
holds at every joint, with the numbers minus four and nought. -/
theorem an_eighth_turn_of_both_ways_taken_twice_is_a_plain_multiple (J : Joint2) :
    jcmul 1 1 (jcmul 1 1 (jcmul 1 1 (jcmul 1 1 J))) = jcmul (-4) 0 J := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jcmul, cmul] <;> ring

/-- After both gain a side, the pair of two numbers is their product as numbers of ways. -/
theorem after_both_gain_a_side_the_pair_of_two_numbers_is_their_product (z w : ℤ × ℤ) :
    pairOf ⟨z.1, z.2, 0, 0⟩ ⟨w.1, w.2, 0, 0⟩ =
      (⟨(APFPaper6.TurnRule.gmul z w).1, (APFPaper6.TurnRule.gmul z w).2, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, APFPaper6.TurnRule.gmul] <;> ring

end APFPaper6.TwoWays
