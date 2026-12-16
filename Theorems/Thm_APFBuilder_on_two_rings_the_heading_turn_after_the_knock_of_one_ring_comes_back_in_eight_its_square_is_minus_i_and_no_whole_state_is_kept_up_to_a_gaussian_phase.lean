/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-16; not gated, not reviewed)
name: APFBuilder_on_two_rings_the_heading_turn_after_the_knock_of_one_ring_comes_back_in_eight_its_square_is_minus_i_and_no_whole_state_is_kept_up_to_a_gaussian_phase
title: On two rings, the heading turn after the knock of one ring comes back in eight; its square is minus i; and no
 whole state is kept up to a Gaussian phase
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-16 14:39 Pacific: "Do both" (the longer ring for light
 masses, and the hand through record 200). Record 144: the occupant may turn its own headings, and re-enter one ring
 alone. Row 551 (Sib's side pass 12): one occupant of two rings, one Gaussian number per ring (call 8, record 141),
 knock0, knockAll, turnHeadings, negT. Row 552: knocking one ring and turning the headings do not commute.
status: RESEARCH. A theorem on row 551's definitions; no definition is added.
statement: 1. The heading turn after the knock of ring 0, done twice, is minus the common knock: minus i on both rings.
 2. Done four times it is minus one, and done eight times it is nothing. 3. No state of two whole Gaussian numbers
 other than nought is taken by it to a Gaussian multiple of itself: c * c = -i has no Gaussian solution.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFBuilder.TwoRingStep

open APFOccupant.TwoRings

theorem iG_mul_iG : iG * iG = -1 := by
  refine Zsqrtd.ext ?_ ?_ <;> simp [iG]

/-- **1. Done twice, it is minus the common knock.** -/
theorem the_step_twice_is_minus_the_common_knock (x : Two) :
    turnHeadings (knock0 (turnHeadings (knock0 x))) = negT (knockAll x) := by
  refine Two.ext ?_ ?_ <;> simp only [turnHeadings, knock0, negT, knockAll, mul_neg]

/-- **2. Done four times it is minus one; done eight times it is nothing.** -/
theorem the_step_four_times_is_minus_one (x : Two) :
    turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0 x))))))) = negT x := by
  rw [the_step_twice_is_minus_the_common_knock, the_step_twice_is_minus_the_common_knock]
  refine Two.ext ?_ ?_ <;> simp only [negT, knockAll]
  · linear_combination x.u * iG_mul_iG
  · linear_combination x.v * iG_mul_iG

theorem the_step_eight_times_is_nothing (x : Two) :
    turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0
      (turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0 (turnHeadings (knock0 x))))))))))))))) = x := by
  rw [the_step_four_times_is_minus_one, the_step_four_times_is_minus_one]
  refine Two.ext ?_ ?_ <;> simp [negT]

/-- **3. No whole state but nought is taken to a Gaussian multiple of itself.** -/
theorem no_whole_state_is_kept_up_to_a_gaussian_phase (x : Two) (c : GaussianInt)
    (h : turnHeadings (knock0 x) = ⟨c * x.u, c * x.v⟩) : x = ⟨0, 0⟩ := by
  have h1 : -x.v = c * x.u := congrArg Two.u h
  have h2 : iG * x.u = c * x.v := congrArg Two.v h
  have key : (c * c + iG) * x.u = 0 := by linear_combination h2 - c * h1
  have hc : c * c + iG ≠ 0 := by
    intro hz
    have him := congrArg Zsqrtd.im hz
    simp [iG, Zsqrtd.im_add, Zsqrtd.im_mul] at him
    have h3 : 2 * (c.re * c.im) = -1 := by linarith
    generalize c.re * c.im = t at h3
    omega
  have hu : x.u = 0 := (mul_eq_zero.mp key).resolve_left hc
  have hv : x.v = 0 := by rw [hu, mul_zero] at h1; exact neg_eq_zero.mp h1
  exact Two.ext hu hv

end APFBuilder.TwoRingStep
