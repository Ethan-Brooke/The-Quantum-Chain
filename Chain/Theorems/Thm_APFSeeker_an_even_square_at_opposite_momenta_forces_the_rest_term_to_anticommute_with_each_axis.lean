/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_an_even_square_at_opposite_momenta_forces_the_rest_term_to_anticommute_with_each_axis
title: Equality of squared generators at opposite momenta is equivalent to anticommutation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Equality of squared generators at opposite momenta is equivalent to anticommutation. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem oppositeMomenta (M A : M4) :
    EvenSquare M A ↔ M * A = -(A * M) := by
  unfold EvenSquare
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  constructor
  · intro h
    ext i j
    have e := congrArg (fun B : M4 => B i j) h
    simp only [Matrix.add_apply,Matrix.sub_apply] at e
    simp only [Matrix.neg_apply]
    linear_combination e / 2
  · intro h
    rw [h]
    abel

theorem blockConstraints (P Q R S G : M2)
    (h : EvenSquare (fromBlocks P Q R S) (alphaM G)) :
    P * G = -(G * P) ∧ Q * G = G * Q ∧ R * G = G * R ∧ S * G = -(G * S) := by
  rw [oppositeMomenta] at h
  simp [alphaM, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj] at h
  exact ⟨h.1,h.2.1,h.2.2.1,neg_eq_iff_eq_neg.mp h.2.2.2⟩

end Seeker.Mass206
