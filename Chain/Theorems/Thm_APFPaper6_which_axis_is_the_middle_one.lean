/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_which_axis_is_the_middle_one
title: No order of the axes both reads the same backwards and is the same after the three-fold turn of the grid; and the plain part of the numbers multiplied there and back is the same whichever axis is the middle one
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 c603cb6deb34e267c4d10b48f0e32ca6cf2aa956a8ef16dbad51dd530bbaff84), kept in Old/ as
 Thm_APFPaper6_which_axis_is_the_middle_one_pre-restating_v189_2026-11-21.lean. No declaration is changed.
 THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: Def_APFPaper6_TurnRule3 (the four-part numbers and their product, pass 61). The author's "Proceed"
 of 2026-11-19 13:51 HST. The question "which axis is the middle one" is what pass 74 left open.
consumes_inputs: none.
statement: (no_order_reads_the_same_backwards_and_is_the_same_after_the_three_fold_turn) an order of the
 axes is a list without end in both directions, saying which of the three axes each record is along.
 Suppose it reads the same backwards from some record, and suppose it is itself again, some records on,
 with every axis replaced by the next. That cannot be.
 (the_plain_part_there_and_back_is_the_same_whichever_axis_is_the_middle) take a number with a plain part
 and a part along the first axis, one with a plain part and a part along the second, one with a plain
 part and a part along the third. Multiply them there and back, in each of the three orders that have a
 different axis in the middle. The plain part of the product is the same in all three: the product, over
 the three axes, of the square of the plain part less the square of the other part.
 (round_and_round_one_way_and_the_other_differ) multiplied once round one way, the plain part is the
 product of the three plain parts less the product of the three other parts; round the other way, it is
 the product of the three plain parts plus the product of the three other parts.
reading: a record along an axis, on a wave of a set length, multiplies the wave's two-part number by a
 number with a plain part and a part along that axis. The plain part of the product over a cycle sets how
 far the wave turns in a cycle, and so how fast it goes. On that reading, which is by hand and not in
 this file: taken there and back, every wave goes as fast whichever axis is the middle one; taken round
 and round, a wave and the same wave going the other way do not go equally fast.
not_claimed: the reading above, in Lean: there is no wave of a set length in this file. That the axes are
 taken there and back. Which axis is the middle one: the first theorem says the grid's turns cannot pick
 it, and nothing here picks it. That the two-part number a wave carries is the same whichever axis is the
 middle one: by machine it is not, at second order.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem no_order_reads_the_same_backwards_and_is_the_same_after_the_three_fold_turn
    (w : ℤ → Fin 3) (c m : ℤ) (hR : ∀ t, w (c - t) = w t) (hT : ∀ t, w (t + m) = w t + 1) : False := by
  have h1 : w (c - m) = w m := hR m
  have h2 : w m = w 0 + 1 := by simpa using hT 0
  have h3 : w c = w (c - m) + 1 := by simpa using hT (c - m)
  have h4 : w c = w 0 := by simpa using hR 0
  rw [h1, h2, h4] at h3
  revert h3
  generalize w 0 = a
  revert a
  decide

theorem the_plain_part_there_and_back_is_the_same_whichever_axis_is_the_middle
    (cx sx cy sy cz sz : ℤ) :
    (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) ∧
      (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cx, sx, 0, 0⟩
        (qmul ⟨cz, 0, 0, sz⟩ ⟨cy, 0, sy, 0⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) ∧
      (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cy, 0, sy, 0⟩
        (qmul ⟨cx, sx, 0, 0⟩ ⟨cz, 0, 0, sz⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [qmul] <;> ring

theorem round_and_round_one_way_and_the_other_differ (cx sx cy sy cz sz : ℤ) :
    (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ ⟨cz, 0, 0, sz⟩)).r = cx * cy * cz - sx * sy * sz ∧
      (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩)).r = cx * cy * cz + sx * sy * sz := by
  refine ⟨?_, ?_⟩ <;> simp only [qmul] <;> ring

end APFPaper6.TurnRule3
