/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper5_K3_CarrierOverNumbers
title: The checklist of a carrier of two held components, said over any numbers that add and multiply, whole numbers among them; the cross term of cost and the quarter turn on four such coordinates; and whole coordinates read as real ones
inputs_revision: 2026-11-18.3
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
