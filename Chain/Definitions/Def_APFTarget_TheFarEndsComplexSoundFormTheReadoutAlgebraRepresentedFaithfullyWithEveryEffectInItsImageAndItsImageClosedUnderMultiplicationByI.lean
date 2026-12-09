/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFTarget_TheFarEndsComplexSoundFormTheReadoutAlgebraRepresentedFaithfullyWithEveryEffectInItsImageAndItsImageClosedUnderMultiplicationByI
title: The far end's complex sound form: items (i) to (iv), with the fragment's readout algebra represented faithfully on the same carrier, every effect in its image, and its image closed under multiplication by i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's words of 2026-12-03 06:32, relayed unchanged by Sib in MSG_sib_027: "Yes,
 proceed as advised.", call C of her TEE_UP of 06:29, option (b): "add a second, stronger form beside it.
 Nothing is deleted. The fragment's readout algebra is represented faithfully, and its image is closed under
 multiplication by i." Record 100. The far end of pass 277: Fragment, SoundRep and SoundTarget
 (Def_APFTarget_TheFarEndPaper5sSoundFragment..., sha256 3cf5c32a...d24c4b), unchanged. Paper 5 Supplement
 v7.33, the corollary at 1856 and 2041 to 2048 ("a finite complex C*-algebra representation"), as Sib's page
 reads them.
status: A DEFINITION of a target. Nothing here says any fragment meets it. The readout algebra A is SUPPLIED:
 that A is the fragment's readout algebra, as K2 gives it, is the instantiation's claim, not this file's.
 SoundTarget is not changed and stays beside it.
statement: in words.
 1. ComplexReadoutRep F A: a representation of F meeting items (i) to (iv), together with a homomorphism of
    real algebras from A to the matrices on the same carrier that is one to one, has every effect in its
    image, and has its image closed under multiplication by i.
 2. ComplexSoundTarget F A: F has such a representation with readout algebra A.
note: The theorem file beside this one proves that the complex form gives the sound form, and that it makes A
 complex: it has a central element whose square is minus one. Sib's file of 06:04 shows no full real matrix
 block and no quaternion algebra has one, and her note of 06:29 shows a real theory meets SoundTarget. So a real
 theory whose readout algebra is a real matrix block meets SoundTarget and fails this form. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

namespace APFTarget

/-- The far end's complex sound form, on one carrier: items (i) to (iv), with the readout algebra `A`
represented faithfully on the same carrier, every effect in its image, and its image closed under
multiplication by `i`. -/
structure ComplexReadoutRep (F : Fragment) (A : Type) [Ring A] [Algebra ℝ A] where
  /-- Items (i) to (iv). -/
  R : SoundRep F
  /-- The readout algebra's representation, as real algebras. -/
  π : A →ₐ[ℝ] Matrix (Fin R.n) (Fin R.n) ℂ
  /-- Faithful: one to one. -/
  faithful : Function.Injective π
  /-- Every effect lies in the image. -/
  effects_in_image : ∀ x, ∃ a : A, π a = R.e x
  /-- The image is closed under multiplication by `i`. -/
  image_closed_under_i : ∀ a : A, ∃ a' : A, π a' = Complex.I • π a

/-- The target, complex sound form: the fragment has such a representation with readout algebra `A`. -/
def ComplexSoundTarget (F : Fragment) (A : Type) [Ring A] [Algebra ℝ A] : Prop :=
  Nonempty (ComplexReadoutRep F A)

end APFTarget
