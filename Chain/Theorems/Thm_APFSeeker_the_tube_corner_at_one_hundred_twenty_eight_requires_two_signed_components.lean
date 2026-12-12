/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_tube_corner_at_one_hundred_twenty_eight_requires_two_signed_components
title: The selected tube setting has weight 128 and a native Gaussian corner on one integer axis cannot supply it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, R4 local six-tick matrices, the original gain projections, and Seeker 124.
status: Exact numerical and projection comparisons on the named original field.
statement: A single-axis integer corner has a square weight, while the target tube corner has weight 128 and its two signed amplitude components have magnitude eight on the selected input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ASelectedOriginalCornerAndItsIntegerWeight
import Theorems.Thm_APFSeeker_the_sixteen_tube_form_weights_on_the_original_written_packet

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TubeJoint APFSib.Place

namespace Seeker.Corner126

theorem projected (J : TwoWays.Joint2) (a b : Bool) :
    TwoWays.jweight (TwoWays.gainSecond b (TwoWays.gainFirst a J)) = score J a b := by
  cases a <;> cases b <;>
    simp [score,coords,TwoWays.jweight,TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,weight]

theorem complexReading (J : TwoWays.Joint2) (a b : Bool) :
    Complex.normSq (toC J (ix a,ix b)) = (score J a b : ℝ) := by
  cases a <;> cases b <;> simp [score,coords,toC,ix,cpart,Complex.normSq_apply,pow_two]

theorem nonsquare (n : ℤ) : n ^ 2 ≠ 128 := by
  intro eq
  have hi : n ≤ 11 := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ n-12 by omega) (show 0 ≤ n+12 by omega)]
  have lo : -11 ≤ n := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ -12-n by omega) (show 0 ≤ 12-n by omega)]
  nlinarith [mul_nonneg (show 0 ≤ 11-n by omega) (show 0 ≤ n+11 by omega)]

theorem fromAxis (J : TwoWays.Joint2) (a b : Bool)
    (onAxis : (coords J a b).1 = 0 ∨ (coords J a b).2 = 0) :
    (∃ n : ℤ, score J a b = n^2) ∧ score J a b ≠ 128 := by
  have square : ∃ n : ℤ, score J a b = n^2 := by
    rcases onAxis with h | h
    · exact ⟨(coords J a b).2,by simp [score,h]⟩
    · exact ⟨(coords J a b).1,by simp [score,h]⟩
  obtain ⟨n,eq⟩ := square
  exact ⟨⟨n,eq⟩,eq ▸ nonsquare n⟩

theorem tubeWeight (p q : V3) :
    TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks p q 0 2 (⟨4,0,0,0⟩,⟨0,4,0,0⟩) = 128 := by
  rw [Table124.onPacket]
  change (16 : ℝ)*8 = 128
  norm_num

/-- The positive first-side component is 4. Context 2 picks the row of the second local
six-tick matrix by the second place's x parity. Both quadratures contribute 64. -/
theorem tubeQuadratures (q : V3) :
    let z : ℂ := sixMat q (ix (ctxSideAt q 2)) 0 * 4
    z.re^2 = 64 ∧ z.im^2 = 64 := by
  have side : ctxSideAt q 2 = decide (q.x % 2 = 1) := rfl
  by_cases x : q.x % 2 = 0 <;> by_cases y : q.y % 2 = 0
  all_goals have odd : q.x % 2 = 1 ↔ ¬ q.x % 2 = 0 := by omega
  all_goals norm_num [sixMat,byClass,x,y,side,odd,ix,F00,F01,F10,F11,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

end Seeker.Corner126
