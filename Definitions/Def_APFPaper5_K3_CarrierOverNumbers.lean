/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper5_K3_CarrierOverNumbers
title: The checklist of a carrier of two held components, said over any numbers that add and multiply, whole numbers among them; the cross term of cost and the quarter turn on four such coordinates; and whole coordinates read as real ones
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 15a6e18d54419db669d13b50156888a9d838ec556c4204cbcd9608214e4ae5f9), kept in Old/ as
 Def_APFPaper5_K3_CarrierOverNumbers_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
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
source: Def_APFPaper5_K3_CarrierFrame (the checklist IsTwoComponentCarrier, 2026-11-13), restated. The
 author's "Excellent. Proceed." of 2026-11-19 19:25 HST, to this seat's item 1: "restate the checklist in
 a form whole numbers can meet, and keep the real one as the limit".
status: SUPPLIED. A second form of a checklist of the K layer. The first form is not changed and stays the
 K layer's checklist; this one is beside it.
statement: IsTwoComponentCarrierOver R B J a b is the checklist of Def_APFPaper5_K3_CarrierFrame, clause
 for clause, with the numbers taken from R in place of the real numbers. coordCrossOver and
 coordQuarterOver are the cross term of cost and the quarter turn on four coordinates from R.
 castCoords reads four whole coordinates as real ones.
-/
import Definitions.Def_APFPaper5_K3_CarrierFrame
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Int.Cast.Lemmas

set_option autoImplicit false
namespace APFPaper5.K3

/-- The checklist of a carrier of two held components, over the numbers `R`. -/
def IsTwoComponentCarrierOver (R : Type*) [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    (B : W → W → R) (J : W → W) (a b : W) : Prop :=
  ((∀ e e' p, B (e + e') p = B e p + B e' p) ∧ (∀ (r : R) e p, B (r • e) p = r * B e p) ∧
      (∀ e p p', B e (p + p') = B e p + B e p') ∧ (∀ (r : R) e p, B e (r • p) = r * B e p)) ∧
    (∀ x y : W, B x y = B y x) ∧
    (∀ x y : W, J (x + y) = J x + J y) ∧ (∀ (r : R) (x : W), J (r • x) = r • J x) ∧
    (∀ x : W, J (J x) = -x) ∧ (∀ x y : W, B (J x) (J y) = B x y) ∧
    B a a = 1 ∧ B b b = 1 ∧ B a b = 0 ∧ B a (J b) = 0 ∧
    ∀ v : W, ∃ x y z w : R, v = x • a + y • J a + z • b + w • J b

/-- The cross term of cost on four coordinates from `R`. -/
def coordCrossOver {R : Type*} [CommRing R] (x y : R × R × R × R) : R :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2

/-- The quarter turn on four coordinates from `R`. -/
def coordQuarterOver {R : Type*} [CommRing R] (x : R × R × R × R) : R × R × R × R :=
  (-x.2.1, x.1, -x.2.2.2, x.2.2.1)

/-- Four whole coordinates read as real ones. -/
def castCoords (x : ℤ × ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ × ℝ :=
  ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2 : ℝ))

end APFPaper5.K3
