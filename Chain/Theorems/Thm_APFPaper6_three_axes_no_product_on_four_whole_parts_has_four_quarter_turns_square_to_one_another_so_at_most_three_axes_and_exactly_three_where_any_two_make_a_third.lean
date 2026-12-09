/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper6_three_axes_no_product_on_four_whole_parts_has_four_quarter_turns_square_to_one_another_so_at_most_three_axes_and_exactly_three_where_any_two_make_a_third
title: Three axes: no product on four whole parts has four quarter turns square to one another, so at most three
 axes have sides square to one another, and exactly three where the sides of any two make the side of a third
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:22 Pacific: "see latest from sib, shes going after
 1 and 2". A direction; not a ruling. BASIS version 13: three axes is the one named choice left under the six
 ends; "said with three" (21 Nov 08:14), not ruled. Rulings named, by the records on file: calls 1 and 8
 (record 109), with Sib's rows 407 and 418, the grid's number at a point has four whole parts, the signs of two
 modulators' two outputs; 20 Nov 13:10, numbers add where ways meet; call 22 (record 118), numbers compose
 along a way, associatively, with the plain one as the number of no turn; record 104, a turn done twice is the
 reverse; 19 Nov 07:30, a corner of a way is a quarter turn of what it holds; 21 Nov 08:14, at a corner the
 quarter turn is about the third axis, the one square to both headings, said with three. "Square" is said of
 two members when their two products are opposite (this seat's file of 21 November). Row 417: the grid's
 product is the quaternion product. Imported: Mathlib's quaternion algebra and rank over the whole numbers.
status: PROVED, from the named hypotheses of each statement. No definition is added. Statements 1 to 3 assume
 no form of the product beyond its laws; statements 4 to 6 are said of the grid's product.
statement: in words. The four parts are those of a quaternion over the whole numbers, used for their adding
 only, with the one as the number of no turn; the product is any product with the laws named.
 1. No product on four whole parts that adds where ways meet, composes along a way, and has one as the number
    of no turn, has four quarter turns square to one another.
 2. So where each axis has a side that is a quarter turn under such a product, and the sides of two different
    axes are square, there are at most three axes.
 3. And where moreover the product of the sides of any two different axes is the side of an axis, and there are
    two axes, there are exactly three.
 4. Under the grid's product, a number that is a quarter turn is one of six: the first, second or third unit,
    or its reverse.
 5. Under the grid's product, two quarter turns are square exactly when neither is the other or its reverse.
 6. Under the grid's product, the three units are quarter turns square to one another, and the third is the
    product of the first two. So three is reached.
note: What it shows. Statement 1 is a count of parts, not a choice of product: a number and its quarter turns
 square to one another are as many independent whole-number directions as there are, and four parts leave room
 for one number of no turn and three such turns. So no fourth axis has a side, whatever the product, once its
 laws are those ruled (statement 2). Statement 3 is the ruling of 21 Nov 08:14, said of any two axes: given a
 corner, the third axis is there, and no fourth. WHAT IT DOES NOT SHOW. That the ruling of 21 Nov 08:14 is said
 of any two axes, however many there are: it is "said with three". That every axis has a side that is a quarter
 turn of the way's number: record 104 and 19 Nov 07:30 are read so, as in this seat's files of 19 to 21
 November. That there is a corner. The hand. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace APFPaper6.ThreeAxes

/-- **1. No product on four whole parts that adds where ways meet, composes along a way, and has one as the
number of no turn, has four quarter turns square to one another.** -/
theorem no_product_on_four_whole_parts_that_adds_and_composes_with_one_as_no_turn_has_four_quarter_turns_square_to_one_another
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (u : Fin 4 → QuaternionAlgebra ℤ (-1) 0 (-1)) (hq : ∀ a, m (u a) (u a) = -1)
    (hsq : ∀ a b, a ≠ b → m (u a) (u b) = -(m (u b) (u a))) : False := by
  let L : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun b => AddMonoidHom.mk' (fun a => m a b) (fun a a' => hl a a' b)
  let R : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun a => AddMonoidHom.mk' (fun b => m a b) (fun b b' => hr a b b')
  have sl : ∀ (n : ℤ) a b, m (n • a) b = n • m a b := fun n a b => map_zsmul (L b) n a
  have sr : ∀ (n : ℤ) a b, m a (n • b) = n • m a b := fun n a b => map_zsmul (R a) n b
  have nl : ∀ a b, m (-a) b = -(m a b) := fun a b => map_neg (L b) a
  have nr : ∀ a b, m a (-b) = -(m a b) := fun a b => map_neg (R a) b
  -- turning by `u k` on both sides
  let C : Fin 4 → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun k => -((L (u k)).comp (R (u k)))
  have C1 : ∀ k, C k 1 = 1 := by
    intro k; show -(m (m (u k) 1) (u k)) = 1; rw [h1r, hq, neg_neg]
  have Cs : ∀ k, C k (u k) = u k := by
    intro k; show -(m (m (u k) (u k)) (u k)) = u k; rw [hq, nl, h1l, neg_neg]
  have Co : ∀ k j, k ≠ j → C k (u j) = -(u j) := by
    intro k j hkj
    show -(m (m (u k) (u j)) (u k)) = -(u j)
    rw [hsq k j hkj, nl, has, hq, nr, h1r, neg_neg]
  have half : ∀ x : QuaternionAlgebra ℤ (-1) 0 (-1), x + x = 0 → x = 0 := by
    intro x h
    have h0 := congrArg QuaternionAlgebra.re h
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    simp at h0 h1 h2 h3
    ext <;> simp <;> omega
  have one_re : ∀ n : ℤ, (n • (1 : QuaternionAlgebra ℤ (-1) 0 (-1))) = 0 → n = 0 := by
    intro n h
    have := congrArg QuaternionAlgebra.re h
    simpa using this
  -- a single quarter turn times a whole number is nothing only when the number is nought
  have unit_zero : ∀ (k : Fin 4) (n : ℤ), n • u k = 0 → n = 0 := by
    intro k n h
    have e : m (n • u k) (u k) = 0 := by rw [h]; exact (L (u k)).map_zero
    rw [sl, hq] at e
    apply one_re
    have : n • (-(1 : QuaternionAlgebra ℤ (-1) 0 (-1))) = 0 := e
    rw [smul_neg, neg_eq_zero] at this
    exact this
  have key : ∀ g : Fin 5 → ℤ,
      g 0 • (1 : QuaternionAlgebra ℤ (-1) 0 (-1)) + g 1 • u 0 + g 2 • u 1 + g 3 • u 2 + g 4 • u 3 = 0 →
      ∀ i, g i = 0 := by
    intro g hg
    -- step 1: the plain part and the first turn
    have hA := congrArg (C 0) hg
    simp only [map_add, map_zsmul, map_zero, C1, Cs, Co 0 1 (by decide), Co 0 2 (by decide),
      Co 0 3 (by decide)] at hA
    have e1 : g 0 • (1 : QuaternionAlgebra ℤ (-1) 0 (-1)) + g 1 • u 0 = 0 := by
      apply half
      have := congrArg₂ (· + ·) hg hA
      simp only [add_zero] at this
      rw [← this]; simp only [smul_neg]; abel
    have e1' : m (u 0) (g 0 • (1 : QuaternionAlgebra ℤ (-1) 0 (-1)) + g 1 • u 0) = 0 := by
      rw [e1]; exact (R (u 0)).map_zero
    rw [hr, sr, sr, h1r, hq] at e1'
    have e2 : (g 0 * g 0 + g 1 * g 1) • (1 : QuaternionAlgebra ℤ (-1) 0 (-1)) = 0 := by
      have := congrArg₂ (fun x y => g 0 • x - g 1 • y) e1 e1'
      simp only [smul_zero, sub_zero] at this
      rw [← this]
      simp only [smul_add, smul_neg, add_smul, mul_smul]
      rw [smul_comm (g 0) (g 1)]
      abel
    have g01 := one_re _ e2
    have g0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have g1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    -- step 2
    have hB := congrArg (C 1) hg
    simp only [map_add, map_zsmul, map_zero, Cs, Co 1 2 (by decide), Co 1 3 (by decide)] at hB
    have e3 : g 2 • u 1 = 0 := by
      apply half
      have := congrArg₂ (· + ·) hg hB
      simp only [add_zero] at this
      rw [← this]; simp only [smul_neg]; abel
    have g2 := unit_zero 1 _ e3
    rw [e3, zero_add] at hg
    -- step 3
    have hC := congrArg (C 2) hg
    simp only [map_add, map_zsmul, map_zero, Cs, Co 2 3 (by decide)] at hC
    have e4 : g 3 • u 2 = 0 := by
      apply half
      have := congrArg₂ (· + ·) hg hC
      simp only [add_zero] at this
      rw [← this]; simp only [smul_neg]; abel
    have g3 := unit_zero 2 _ e4
    rw [e4, zero_add] at hg
    have g4 := unit_zero 3 _ hg
    intro i
    fin_cases i <;> assumption
  have li : LinearIndependent ℤ ![(1 : QuaternionAlgebra ℤ (-1) 0 (-1)), u 0, u 1, u 2, u 3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply key g
    simpa [Fin.sum_univ_five, add_assoc] using hg
  have := li.fintype_card_le_finrank
  rw [QuaternionAlgebra.finrank_eq_four] at this
  simp at this

/-- **2. So where each axis has a side that is a quarter turn under such a product, and the sides of two
different axes are square, there are at most three axes.** -/
theorem so_axes_whose_sides_are_quarter_turns_square_to_one_another_are_at_most_three {A : Type*} [Fintype A]
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (s : A → QuaternionAlgebra ℤ (-1) 0 (-1)) (hq : ∀ a, m (s a) (s a) = -1)
    (hsq : ∀ a b, a ≠ b → m (s a) (s b) = -(m (s b) (s a))) : Fintype.card A ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ Fintype.card A := by omega
  let e := (Fintype.equivFin A).symm
  let u : Fin 4 → QuaternionAlgebra ℤ (-1) 0 (-1) := fun i => s (e (Fin.castLE h4 i))
  refine no_product_on_four_whole_parts_that_adds_and_composes_with_one_as_no_turn_has_four_quarter_turns_square_to_one_another
    m hl hr has h1l h1r u (fun i => hq _) ?_
  intro i j hij
  apply hsq
  intro he
  exact hij (Fin.castLE_injective h4 (e.injective he))

/-- **3. And where moreover the product of the sides of any two different axes is the side of an axis, and
there are two axes, there are exactly three.** -/
theorem and_where_the_sides_of_any_two_axes_make_the_side_of_an_axis_and_there_are_two_there_are_exactly_three
    {A : Type*} [Fintype A]
    (m : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1))
    (hl : ∀ a b c, m (a + b) c = m a c + m b c) (hr : ∀ a b c, m a (b + c) = m a b + m a c)
    (has : ∀ a b c, m (m a b) c = m a (m b c)) (h1l : ∀ a, m 1 a = a) (h1r : ∀ a, m a 1 = a)
    (s : A → QuaternionAlgebra ℤ (-1) 0 (-1)) (hq : ∀ a, m (s a) (s a) = -1)
    (hsq : ∀ a b, a ≠ b → m (s a) (s b) = -(m (s b) (s a)))
    (hthird : ∀ a b, a ≠ b → ∃ c, s c = m (s a) (s b)) (htwo : ∃ a b : A, a ≠ b) :
    Fintype.card A = 3 := by
  classical
  refine le_antisymm (so_axes_whose_sides_are_quarter_turns_square_to_one_another_are_at_most_three
    m hl hr has h1l h1r s hq hsq) ?_
  let R : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun a => AddMonoidHom.mk' (fun b => m a b) (fun b b' => hr a b b')
  let L : QuaternionAlgebra ℤ (-1) 0 (-1) → QuaternionAlgebra ℤ (-1) 0 (-1) →+ QuaternionAlgebra ℤ (-1) 0 (-1) :=
    fun b => AddMonoidHom.mk' (fun a => m a b) (fun a a' => hl a a' b)
  have nr : ∀ a b, m a (-b) = -(m a b) := fun a b => map_neg (R a) b
  have nl : ∀ a b, m (-a) b = -(m a b) := fun a b => map_neg (L b) a
  obtain ⟨a, b, hab⟩ := htwo
  obtain ⟨c, hc⟩ := hthird a b hab
  have bad : ∀ x : A, m (s x) (s x) = -(m (s x) (s x)) → False := by
    intro x hx
    rw [hq x] at hx
    have := congrArg QuaternionAlgebra.re hx
    simp at this
  have hac : c ≠ a := by
    intro h
    apply bad a
    have e : m (s c) (s a) = -(m (s a) (s c)) := by
      rw [hc, has, hsq b a (Ne.symm hab), nr]
    rw [h] at e
    exact e
  have hbc : c ≠ b := by
    intro h
    apply bad b
    have e : m (s c) (s b) = -(m (s b) (s c)) := by
      rw [hc, has, hq b, nr, h1r, ← has, hsq b a (Ne.symm hab), nl, has, hq b, nr, h1r, neg_neg]
    rw [h] at e
    exact e
  have h3 : ({a, b, c} : Finset A).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac.symm, hbc.symm, rfl⟩
  calc 3 = ({a, b, c} : Finset A).card := h3.symm
    _ ≤ Fintype.card A := Finset.card_le_univ _

/-- **4. Under the grid's product, a number that is a quarter turn is one of six: the first, second or third
unit, or its reverse.** -/
theorem under_the_grids_product_a_quarter_turn_is_one_of_six_the_three_units_and_their_reverses (u : QuaternionAlgebra ℤ (-1) 0 (-1)) (h : u * u = -1) :
    u = ⟨0, 1, 0, 0⟩ ∨ u = ⟨0, -1, 0, 0⟩ ∨ u = ⟨0, 0, 1, 0⟩ ∨ u = ⟨0, 0, -1, 0⟩ ∨
      u = ⟨0, 0, 0, 1⟩ ∨ u = ⟨0, 0, 0, -1⟩ := by
  obtain ⟨r, x, y, z⟩ := u
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp at h0 h1 h2 h3
  have hr : r = 0 := by
    by_contra hr
    have hx : x = 0 := (mul_eq_zero.1 (by linarith : r * x = 0)).resolve_left hr
    have hy : y = 0 := (mul_eq_zero.1 (by linarith : r * y = 0)).resolve_left hr
    have hz : z = 0 := (mul_eq_zero.1 (by linarith : r * z = 0)).resolve_left hr
    subst hx hy hz
    nlinarith [sq_nonneg r]
  subst hr
  have e : x * x + y * y + z * z = 1 := by linarith
  have bx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x + 1)]
  have bx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (x - 1)]
  have by1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y + 1)]
  have by2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (y - 1)]
  have bz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z + 1)]
  have bz2 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z - 1)]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all
/-- **5. Under the grid's product, two quarter turns are square exactly when neither is the other or its
reverse.** -/
theorem under_the_grids_product_two_quarter_turns_are_square_exactly_when_neither_is_the_other_or_its_reverse (u v : QuaternionAlgebra ℤ (-1) 0 (-1)) (hu : u * u = -1) (hv : v * v = -1) :
    u * v = -(v * u) ↔ u ≠ v ∧ u ≠ -v := by
  rcases under_the_grids_product_a_quarter_turn_is_one_of_six_the_three_units_and_their_reverses u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases under_the_grids_product_a_quarter_turn_is_one_of_six_the_three_units_and_their_reverses v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [QuaternionAlgebra.ext_iff]
/-- **6. Under the grid's product, the three units are quarter turns square to one another, and the third is
the product of the first two. So three is reached.** -/
theorem under_the_grids_product_the_three_units_are_quarter_turns_square_to_one_another_and_the_third_is_the_product_of_the_first_two :
    (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩ = -1 ∧ (⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ = -1 ∧
      (⟨0, 0, 0, 1⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 0, 1⟩ = -1 ∧
      (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ = -((⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩) ∧
      (⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 0, 1⟩ = -((⟨0, 0, 0, 1⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩) ∧
      (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 0, 1⟩ = -((⟨0, 0, 0, 1⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 1, 0, 0⟩) ∧
      (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℤ (-1) 0 (-1)) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

end APFPaper6.ThreeAxes
