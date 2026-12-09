/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_descent_read_backwards_a_quarter_turn_keeps_a_faithful_image_just_when_it_lies_in_it_and_one_exists_just_when_the_algebra_has_a_central_element_squaring_to_minus_one
title: The descent read backwards: a quarter-turn keeps a faithful image just when it lies in it, and one exists just when the algebra has a central element squaring to minus one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's descent of this morning, imported. Paper 5 Supplement v7.33, as that file
 cites it, read and not edited. The author's word is named in the page of 2026-12-03 that carries this file.
status: PROVED as stated. For any rings. Nothing here is a world. A check on what K3's hypothesis says once clauses 13 to 20 are cut off.
statement: in words. For any ring map, an element of the target keeps the image (its product with each image
 element is an image element) just when it lies in the image. A central element squaring to minus one is sent
 to a quarter-turn that commutes with the image and keeps it. So, for a faithful map, a quarter-turn that
 commutes with the image and keeps it exists just when the algebra has a central element squaring to minus
 one. Read with the descent of this morning: the three properties asked of the quarter-turn say no more and no
 less than that the algebra is complex.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_descent_a_quarter_turn_that_commutes_with_a_faithful_image_and_keeps_it_comes_from_one_central_element_squaring_to_minus_one_which_makes_the_algebra_complex

set_option autoImplicit false

namespace APFSib.DescentBackwards

/-- An element keeps the image of a ring map just when it lies in the image. -/
theorem an_element_keeps_the_image_of_a_ring_map_just_when_it_lies_in_the_image
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (J : B) :
    (∀ a : A, ∃ a' : A, π a' = J * π a) ↔ ∃ j : A, π j = J := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h 1
    exact ⟨j, by rw [hj, map_one, mul_one]⟩
  · rintro ⟨j, rfl⟩ a
    exact ⟨j * a, map_mul π j a⟩

/-- A central element squaring to minus one is sent to a quarter-turn that commutes with the image and
keeps it. -/
theorem a_central_element_squaring_to_minus_one_is_sent_to_a_quarter_turn_that_commutes_with_the_image_and_keeps_it
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (j : A) (hj : j * j = -1)
    (hc : ∀ a : A, j * a = a * j) :
    π j * π j = -1 ∧ (∀ a : A, π j * π a = π a * π j) ∧ ∀ a : A, ∃ a' : A, π a' = π j * π a := by
  refine ⟨?_, fun a => ?_, fun a => ⟨j * a, map_mul π j a⟩⟩
  · rw [← map_mul, hj, map_neg, map_one]
  · rw [← map_mul, ← map_mul, hc a]

/-- For a faithful map, a quarter-turn that commutes with the image and keeps it exists just when the
algebra has a central element squaring to minus one. -/
theorem a_faithful_image_has_a_quarter_turn_that_commutes_with_it_and_keeps_it_just_when_the_algebra_has_a_central_element_squaring_to_minus_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (hπ : Function.Injective π) :
    (∃ J : B, J * J = -1 ∧ (∀ a : A, J * π a = π a * J) ∧ ∀ a : A, ∃ a' : A, π a' = J * π a) ↔
      ∃ j : A, j * j = -1 ∧ ∀ a : A, j * a = a * j := by
  constructor
  · rintro ⟨J, hJ, hcomm, hclos⟩
    obtain ⟨j, -, hc, hj, -⟩ :=
      APFSib.Descent.the_quarter_turn_descends_to_exactly_one_central_element_that_squares_to_minus_one
        π hπ J hJ hcomm hclos
    exact ⟨j, hj, hc⟩
  · rintro ⟨j, hj, hc⟩
    exact ⟨π j,
      a_central_element_squaring_to_minus_one_is_sent_to_a_quarter_turn_that_commutes_with_the_image_and_keeps_it
        π j hj hc⟩

end APFSib.DescentBackwards
