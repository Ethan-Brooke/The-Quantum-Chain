/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_joining_a_wave_to_its_partner_through_any_four_part_number_of_weight_one_the_corner_joining_doubles_the_weight_exactly_when_that_number_taken_twice_is_the_reverse
title: On the builder's four-part numbers. Join a wave to its partner through any four-part number of weight
 one, in place of the turn about the last axis. The corner joining, each plus the other carried through that
 number, doubles the weight of every pair exactly when the number's first part is nought, which is exactly
 when the number taken twice is the reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 07:59 Pacific: "Proceed". A direction, NOT a ruling. The builder's
 Def_APFPaper6_TurnRule3 (Num4, qmul, weight) and Def_APFPaper6_LongWaves3 (nadd), imported and not changed.
 His Thm_APFPaper6_between_a_way_and_a_hold has the weight of a joined pair kept at every turn for his own
 joiner; its statement was read. Here the joiner is left open and the weight is what fixes it.
status: SUPPLIED definitions under every statement (the builder's four-part number, its product and its
 weight). The statements are identities and equivalences of whole numbers. NOT derived: that the corner joining
 keeps the weight up to its size.
statement: in words. (1) For any four-part number u and any pair, the weight of the pair after the corner
 joining through u is one plus the weight of u, times the weight of the pair, plus four times the first part of
 u times the sum of the products of the pair's like parts. (2) A four-part number of weight one, taken twice,
 is the reverse exactly when its first part is nought. (3) For u of weight one, the corner joining through u
 doubles the weight of every pair exactly when the first part of u is nought. (4) So it does exactly when u
 taken twice is the reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_LongWaves3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.TheWeightFixesTheJoiner

open APFPaper6.TurnRule3

/-- 1. The weight after the corner joining through any four-part number. -/
theorem the_weight_of_a_pair_after_the_corner_joining_through_any_four_part_number
    (u : Num4) (ψ : Num4 × Num4) :
    weight (nadd ψ.1 (qmul u ψ.2)) + weight (nadd ψ.2 (qmul u ψ.1))
      = (1 + weight u) * (weight ψ.1 + weight ψ.2)
        + 4 * u.r * (ψ.1.r * ψ.2.r + ψ.1.x * ψ.2.x + ψ.1.y * ψ.2.y + ψ.1.z * ψ.2.z) := by
  simp only [weight, nadd, qmul]
  ring

/-- 2. A four-part number of weight one, taken twice, is the reverse exactly when its first part is nought. -/
theorem a_four_part_number_of_weight_one_taken_twice_is_the_reverse_exactly_when_its_first_part_is_nought
    (u : Num4) (hu : weight u = 1) :
    qmul u u = ⟨-1, 0, 0, 0⟩ ↔ u.r = 0 := by
  obtain ⟨r, x, y, z⟩ := u
  simp only [weight] at hu
  constructor
  · intro h
    have h1 := congrArg Num4.r h
    simp only [qmul] at h1
    have h5 : r * r = 0 := by nlinarith [hu, h1]
    exact mul_self_eq_zero.mp h5
  · intro hr
    change r = 0 at hr
    subst hr
    ext <;> simp only [qmul] <;> nlinarith [hu]

/-- 3. For a number of weight one, the corner joining through it doubles the weight of every pair exactly when
its first part is nought. -/
theorem through_a_number_of_weight_one_the_corner_joining_doubles_every_weight_exactly_when_its_first_part_is_nought
    (u : Num4) (hu : weight u = 1) :
    (∀ ψ : Num4 × Num4,
        weight (nadd ψ.1 (qmul u ψ.2)) + weight (nadd ψ.2 (qmul u ψ.1)) = 2 * (weight ψ.1 + weight ψ.2))
      ↔ u.r = 0 := by
  constructor
  · intro h
    have h1 := h (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)
    rw [the_weight_of_a_pair_after_the_corner_joining_through_any_four_part_number, hu] at h1
    simp only [weight] at h1
    linarith
  · intro hr ψ
    rw [the_weight_of_a_pair_after_the_corner_joining_through_any_four_part_number, hu, hr]
    ring

/-- 4. So the corner joining doubles every weight exactly when the number taken twice is the reverse. -/
theorem through_a_number_of_weight_one_the_corner_joining_doubles_every_weight_exactly_when_the_number_taken_twice_is_the_reverse
    (u : Num4) (hu : weight u = 1) :
    (∀ ψ : Num4 × Num4,
        weight (nadd ψ.1 (qmul u ψ.2)) + weight (nadd ψ.2 (qmul u ψ.1)) = 2 * (weight ψ.1 + weight ψ.2))
      ↔ qmul u u = ⟨-1, 0, 0, 0⟩ :=
  (through_a_number_of_weight_one_the_corner_joining_doubles_every_weight_exactly_when_its_first_part_is_nought
      u hu).trans
    (a_four_part_number_of_weight_one_taken_twice_is_the_reverse_exactly_when_its_first_part_is_nought u hu).symm

end APFSib.TheWeightFixesTheJoiner
