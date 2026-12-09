/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper6_the_grids_product_is_forced_by_adding_where_ways_meet_composing_along_a_way_and_quarter_turn_axes_and_the_turn_in_place_is_from_the_near_side
title: The grid's product is forced by adding where ways meet, composing along a way and quarter-turn axes; and
 the turn in place is from the near side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 12:42 Pacific: "sib working, proceed". This seat's
 next target by BASIS version 8: the grid's numbers. Rulings named, by the records on file: 20 November 13:10
 HST, numbers add where ways meet and multiply along a way; record 104 set at the half turn, two quarter turns
 of a held way count as the way with its sign turned; 21 November 08:14 HST, at a corner the quarter turn of
 what a way holds is about the third axis; 19 November 13:31 HST (affirmed 20 November 15:25), at a place with
 three directions a way holds one two-part number, read along each axis. The grid's numbers and product as
 typed (Def_APFPaper6_TurnRule3, Def_APFPaper6_ATurnInPlace). Sib's row 412, statement 4. Mathlib's
 quaternion algebra over the whole numbers, used to read a number part by part.
status: PROVED. Statements 1 and 4 have no hypothesis but their data. Statements 2 and 3 are from named
 hypotheses on a product, each the typing of a ruling named in the source line, or of one reading named in
 the note.
statement: in words. A number of the grid is read part by part as a quaternion with whole parts.
 1. The grid's product of two numbers, read part by part, is the quaternion product.
 2. A product of quaternions with whole parts that adds where ways meet (in each factor), composes along a way
    (associative), takes the plain one as the number of no turn, whose first two axis turns each square to
    minus one, whose product of the first two is the third axis's unit, and whose third squares to minus one,
    is the quaternion product.
 3. So, read part by part, any such product of the grid's numbers is the grid's product.
 4. The knock's action on a tally's number is the turn by the unit from the near side, and not from the far
    side: for the tally of one way on the second heading the two differ.
note: What it shows. The grid's product is not a free choice: given that numbers add where ways meet and
 compose along a way (13:10), that each axis turn is a quarter turn whose square is the reverse (record 104),
 and that a corner's quarter turn is about the third axis (08:14), it is Hamilton's product. The turn in place
 is from the near side because that is what the knock does to a number. TWO READINGS NAMED: that composing
 along a way is associative, as 13:10's "multiply along a way" is read; and that the plain one is the number of
 no turn. Not shown: that a number's parts are whole numbers, or that space has three directions; the record of
 21 November 08:14 says neither is ruled. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_field_of_families_the_field_of_marks_is_its_case_of_one_member_at_each_point_row_372s_end_holds_for_it_and_which_fields_of_numbers_are_in_step_with_one
import Mathlib.Algebra.Quaternion

set_option autoImplicit false

namespace APFPaper6.TheGridsProductForced

open APFPaper6.TurnRule3 APFSib.UnitWays

/-- **1. The grid's product of two numbers, read part by part, is the quaternion product.** -/
theorem the_grids_product_of_two_numbers_read_part_by_part_is_the_quaternion_product (p q : Num4) :
    (⟨(qmul p q).r, (qmul p q).x, (qmul p q).y, (qmul p q).z⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) =
      (⟨p.r, p.x, p.y, p.z⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨q.r, q.x, q.y, q.z⟩ := by
  apply QuaternionAlgebra.ext <;> simp [qmul] <;> ring

/-- **2. A product that adds where ways meet, composes along a way, has one as the number of no turn, and has
quarter-turn axes with the third the product of the first two, is the quaternion product.** -/
theorem a_product_that_adds_where_ways_meet_composes_along_a_way_has_one_as_the_number_of_no_turn_and_quarter_turn_axes_with_the_third_the_product_of_the_first_two_is_the_quaternion_product (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (hii : m ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = -1) (hjj : m ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = -1)
    (hij : m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩) (hkk : m ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ = -1) :
    ∀ a b, m a b = a * b := by
  let L : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun b => AddMonoidHom.mk' (fun a => m a b) (fun a a' => hl a a' b)
  let Rr : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun a => AddMonoidHom.mk' (fun b => m a b) (fun b b' => hr a b b')
  have nl : ∀ a b, m (-a) b = -(m a b) := fun a b => (L b).map_neg a
  have nr : ∀ a b, m a (-b) = -(m a b) := fun a b => (Rr a).map_neg b
  have zl : ∀ (n : ℤ) a b, m (n • a) b = n • m a b := fun n a b => map_zsmul (L b) n a
  have zr : ∀ (n : ℤ) a b, m a (n • b) = n • m a b := fun n a b => map_zsmul (Rr a) n b
  have hik : m ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩ = -⟨0, 0, 1, 0⟩ := by rw [← hij, ← has, hii, nl, h1l]
  have hkj : m ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩ = -⟨0, 1, 0, 0⟩ := by rw [← hij, has, hjj, nr, h1r]
  have hki : m ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 1, 0⟩ := by
    have e : m (m (m ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩ = m (-1) ⟨0, 0, 1, 0⟩ := by
      rw [has _ ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩, hij, hkk]
    rw [has, hjj, nr, h1r, nl, h1l] at e
    exact neg_injective e
  have hjk : m ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ = ⟨0, 1, 0, 0⟩ := by
    rw [← hki, has, hik, nr, hkj, neg_neg]
  have hji : m ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = -⟨0, 0, 0, 1⟩ := by
    rw [← hki, has, hii, nr, h1r]
  have dec : ∀ a : QuaternionAlgebra ℤ (-1) 0 (-1), a = a.re • (1 : QuaternionAlgebra ℤ (-1) 0 (-1)) +
      a.imI • (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) + a.imJ • (⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) +
      a.imK • (⟨0, 0, 0, 1⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) := by
    intro a; apply QuaternionAlgebra.ext <;> simp
  intro a b
  rw [dec a, dec b]
  simp only [hl, hr, zl, zr, h1l, h1r, hii, hjj, hkk, hij, hji, hik, hki, hjk, hkj]
  apply QuaternionAlgebra.ext <;> simp <;> ring


/-- **3. So, read part by part, any such product of the grid's numbers is the grid's product.** -/
theorem so_read_part_by_part_any_such_product_of_the_grids_numbers_is_the_grids_product
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (hii : m ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = -1) (hjj : m ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = -1)
    (hij : m ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩) (hkk : m ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 1⟩ = -1)
    (p q : Num4) :
    m ⟨p.r, p.x, p.y, p.z⟩ ⟨q.r, q.x, q.y, q.z⟩ = ⟨(qmul p q).r, (qmul p q).x, (qmul p q).y, (qmul p q).z⟩ := by
  rw [a_product_that_adds_where_ways_meet_composes_along_a_way_has_one_as_the_number_of_no_turn_and_quarter_turn_axes_with_the_third_the_product_of_the_first_two_is_the_quaternion_product
      m hl hr has h1l h1r hii hjj hij hkk,
    the_grids_product_of_two_numbers_read_part_by_part_is_the_quaternion_product]

/-- **4. The knock's action on a tally's number is the turn by the unit from the near side, and not from the far
side.** -/
theorem the_knocks_action_on_a_tallys_number_is_the_turn_by_the_unit_from_the_near_side_and_not_from_the_far_side :
    (∀ n : Tally, numT (knockT n) = qmul ⟨0, 1, 0, 0⟩ (numT n)) ∧
      numT (knockT (single (false, false, false))) ≠ qmul (numT (single (false, false, false))) ⟨0, 1, 0, 0⟩ := by
  refine ⟨fun n => APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number n, ?_⟩
  rw [APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number]
  intro h
  have := congrArg Num4.z h
  simp [APFPaper6.TurnRule3.turnInPlace, qmul, numT, single, numU, APFMark.Inside.signZ] at this

end APFPaper6.TheGridsProductForced
