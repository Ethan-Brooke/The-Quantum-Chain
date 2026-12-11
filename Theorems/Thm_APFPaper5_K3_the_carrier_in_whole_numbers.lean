/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper5_K3_the_carrier_in_whole_numbers
title: The K layer's checklist is met by four coordinates over any numbers that add and multiply, whole numbers among them; the checklist of 2026-11-13 is this one over the real numbers; and the whole-number carrier sits inside the real one with its cost, its quarter turn and its two marks kept
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 afa59c43040141af1b74f72bf2d61df90f0a715cd4684958c03610eec09f41f7), kept in Old/ as
 Thm_APFPaper5_K3_the_carrier_in_whole_numbers_pre-restating_v189_2026-11-21.lean. No declaration is changed.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 16 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-18.3.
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
source: Def_APFPaper5_K3_CarrierOverNumbers; Def_APFPaper5_K3_CarrierFrame and
 Thm_APFPaper5_K3_carrier_representation (2026-11-13). The author's "Excellent. Proceed." of 2026-11-19
 19:25 HST.
consumes_inputs: none.
statement: (coordinate_space_is_carrier_over) for any numbers R that add and multiply, four coordinates
 from R, with the cross term of cost and the quarter turn, meet the checklist over R.
 (the_real_checklist_is_the_checklist_over_the_real_numbers) the checklist IsTwoComponentCarrier is the
 checklist over the real numbers, clause for clause. (the_carrier_in_whole_numbers) so four whole
 coordinates meet the checklist over the whole numbers. (the_whole_number_carrier_sits_in_the_real_one)
 read as real coordinates, whole coordinates keep their cross term of cost, their quarter turn and the
 two marks.
reading: the author's rulings of 2026-11-14 and 2026-11-18 have a continuum only through finer contexts.
 On that reading a place has the carrier in whole numbers, and the carrier in real numbers is what the
 family of finer contexts fills in. That it does fill it in is not shown here.
not_claimed: any limit. That an interface of the ledger is such a carrier. That the K layer's theorems
 stated over the real numbers all hold over the whole numbers: those that divide do not. Any declared
 input.
-/
import Definitions.Def_APFPaper5_K3_CarrierOverNumbers
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K3

theorem coordinate_space_is_carrier_over (R : Type*) [CommRing R] :
    IsTwoComponentCarrierOver R (coordCrossOver (R := R)) (coordQuarterOver (R := R))
      (1, 0, 0, 0) (0, 0, 1, 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' p
    simp only [coordCrossOver, Prod.fst_add, Prod.snd_add]
    ring
  · intro r e p
    simp only [coordCrossOver, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro e p p'
    simp only [coordCrossOver, Prod.fst_add, Prod.snd_add]
    ring
  · intro r e p
    simp only [coordCrossOver, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro x y
    simp only [coordCrossOver]
    ring
  · intro x y
    simp only [coordQuarterOver, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  · intro r x
    simp only [coordQuarterOver, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_neg]
  · intro x
    simp only [coordQuarterOver]
    rfl
  · intro x y
    simp only [coordCrossOver, coordQuarterOver]
    ring
  · simp [coordCrossOver]
  · simp [coordCrossOver]
  · simp [coordCrossOver]
  · simp [coordCrossOver, coordQuarterOver]
  · intro v
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, ?_⟩
    simp [coordQuarterOver]

theorem the_real_checklist_is_the_checklist_over_the_real_numbers {W : Type*} [AddCommGroup W]
    [Module ℝ W] (B : W → W → ℝ) (J : W → W) (a b : W) :
    IsTwoComponentCarrier B J a b ↔ IsTwoComponentCarrierOver ℝ B J a b :=
  Iff.rfl

theorem the_carrier_in_whole_numbers :
    IsTwoComponentCarrierOver ℤ (coordCrossOver (R := ℤ)) (coordQuarterOver (R := ℤ))
      (1, 0, 0, 0) (0, 0, 1, 0) :=
  coordinate_space_is_carrier_over ℤ

theorem the_whole_number_carrier_sits_in_the_real_one (x y : ℤ × ℤ × ℤ × ℤ) :
    coordCross (castCoords x) (castCoords y) = ((coordCrossOver x y : ℤ) : ℝ) ∧
      coordQuarter (castCoords x) = castCoords (coordQuarterOver x) ∧
      castCoords (1, 0, 0, 0) = (1, 0, 0, 0) ∧ castCoords (0, 0, 1, 0) = (0, 0, 1, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coordCross, coordCrossOver, castCoords]
    push_cast
    ring
  · simp [coordQuarter, coordQuarterOver, castCoords]
  · simp [castCoords]
  · simp [castCoords]

end APFPaper5.K3
