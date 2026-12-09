/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_under_the_tube_form_at_every_place_the_two_lines_where_one_part_is_nought_are_singled_out_by_a_making_alone
title: The first test of effect saturation under the tube form, its two easy cases: at every place, the line where the part with the axis is nought and the line where the part against it is nought are each singled out by a making alone
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's words of 11:57 and Sib's proposed test, relayed at 12:09, as in the definition
 file Def_APFOne_TheFirstTestOfEffectSaturationUnderTheTubeFormAtAPlace.
status: Theorems about the SUPPLIED tube form, one way. The test itself is OPEN: only its two easy cases are typed.
statement: in words. At every place, under the tube form:
 1. The empty list, then the making on the heading with the axis, leaves weight nought exactly where the part with
    the axis is nought: that line is singled out.
 2. The empty list, then the making on the heading against the axis, leaves weight nought exactly where the part
    against the axis is nought: that line is singled out.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing.
-/
import Definitions.Def_APFOne_TheFirstTestOfEffectSaturationUnderTheTubeFormAtAPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.TubeForm.FirstTest

theorem two_squares_nought (a b : ℤ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)]
  simp

/-- 1. The line where the part with the axis is nought is singled out by a making alone. -/
theorem the_line_where_the_part_with_the_axis_is_nought_is_singled_out (p : V3) : SingledOut p 1 0 0 0 := by
  refine ⟨[], true, fun v => ?_⟩
  simp only [recordWeightAt, APFOne.Mirror.runThrough, onlyAt, if_true, APFPaper6.MarkWorld.partOn, weight,
    OnLine]
  constructor
  · intro h
    have h2 : v.r ^ 2 + v.x ^ 2 = 0 := by simpa using h
    obtain ⟨h3, h4⟩ := (two_squares_nought v.r v.x).mp h2
    simp [h3, h4]
  · rintro ⟨h1, h2⟩
    simp at h1 h2
    simp [h1, h2]

/-- 2. The line where the part against the axis is nought is singled out by a making alone. -/
theorem the_line_where_the_part_against_the_axis_is_nought_is_singled_out (p : V3) : SingledOut p 0 0 1 0 := by
  refine ⟨[], false, fun v => ?_⟩
  simp only [recordWeightAt, APFOne.Mirror.runThrough, onlyAt, if_true, APFPaper6.MarkWorld.partOn, weight,
    OnLine]
  constructor
  · intro h
    have h2 : v.y ^ 2 + v.z ^ 2 = 0 := by simpa using h
    obtain ⟨h3, h4⟩ := (two_squares_nought v.y v.z).mp h2
    simp [h3, h4]
  · rintro ⟨h1, h2⟩
    simp at h1 h2
    simp [h1, h2]

end APFOne.TubeForm.FirstTest
