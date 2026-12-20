/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-20; research, record 196)
name: APFBuilder_two_checks_at_one_pair_the_turns_agree_and_both_turned_is_a_half_turn_give_the_shared_turn_with_no_first_turn_law_and_one_check_alone_does_not
title: Two checks at one pair (the turns agree, and both turned is a half turn) give the shared turn with no first-turn
 law, and one check alone does not
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-20 12:47 Pacific: "Yes, and let's also formalize and get in tree". Auditor 230
 (the two comparisons at one nonzero Gaussian pair; the three universal laws equivalent for any additive target with
 no orientation chosen; the controls Re z Re w and Re z Im w at a = 1 + i). Record 235 (way C, like members). Rows 3630
 to 3632. This seat's drawing of 12:45 (two equal arms at a right angle, the checkerboard they span, doubling onto it).
status: RESEARCH. It uses the definitions of rows 3630 and of its companion definitions file, and row 3631.
statement: For a joint B, additive in each member:
 1. Valued in any additive group, the three universal laws are equivalent: the turns agree, B(iz,w) = B(z,iw); both
    turned is a half turn, B(iz,iw) = -B(z,w); the far end sees its turn the other way round, B(iz,-iw) = B(z,w).
    No orientation of either turn is assumed.
 2. Valued in the Gaussian integers, the defect D(z,w) = B(iz,w) - B(z,iw) is unchanged when both members are turned,
    and turning the first alone is turning the second alone with the sign changed.
 3. Two checks at one pair of nonzero numbers, the turns agree there and both turned is a half turn there, give the
    shared turn at every pair. No first-turn law is assumed. The proof: the defect vanishes at the four corners
    (z or iz, w or iw), so on every multiple of z against every multiple of w; each number times the norm of z is a
    multiple of z; and a Gaussian integer that is nought when multiplied by a nonzero whole number is nought.
 4. Conversely the shared turn gives both checks at every pair, so at one pair of nonzero numbers the two checks are
    exactly the shared turn.
 5. One check alone does not suffice. At the receiver's reference a = 1 + i, the pairing Re z Re w passes agreement and
    fails the half turn; the pairing Re z Im w passes the half turn and fails agreement. Neither shares the turn.
note: The two checks are Auditor 230's result, typed here at this seat. They restate P10's shared turn at one pair
 and do not derive it; record 235 stands. No count change is claimed: P10 stays charged once, at pairOf. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheDefectOfTheTwoTurnsAndTwoRealPairings
import Theorems.Thm_APFBuilder_P10_at_one_live_pair_the_two_turns_differ_by_one_number_times_the_conjugate_so_one_pair_settles_the_shared_turn_and_on_the_receiver_exchange_cannot

set_option autoImplicit false

namespace APFBuilder.TwoChecks

open APFSib.Commutant APFSib.SharedTurn APFBuilder.OneLivePair

theorem defect_apply (B : GaussianInt →+ GaussianInt →+ GaussianInt) (x y : GaussianInt) :
    defect B x y = B (turnI * x) y - B x (turnI * y) := rfl

/-- A quarter turn twice over is the sign turned, on any number. -/
theorem turn_twice (v : GaussianInt) : turnI * (turnI * v) = -v := by
  rw [← mul_assoc, the_quarter_turn_twice_is_the_sign_turned, neg_one_mul]

/-- **1. The three universal laws are equivalent**, for a joint valued in any additive group. -/
theorem the_three_universal_laws_are_equivalent {V : Type*} [AddCommGroup V]
    (B : GaussianInt →+ GaussianInt →+ V) :
    ((∀ z w, B (turnI * z) w = B z (turnI * w)) ↔ (∀ z w, B (turnI * z) (turnI * w) = -B z w)) ∧
    ((∀ z w, B (turnI * z) (turnI * w) = -B z w) ↔ (∀ z w, B (turnI * z) (-(turnI * w)) = B z w)) := by
  refine ⟨⟨fun h z w => ?_, fun h z w => ?_⟩, ⟨fun h z w => ?_, fun h z w => ?_⟩⟩
  · rw [h z (turnI * w), turn_twice, map_neg]
  · have := h z (-(turnI * w))
    rw [mul_neg, turn_twice, neg_neg, map_neg, neg_neg] at this
    exact this
  · rw [map_neg, h, neg_neg]
  · have := h z w
    rw [map_neg] at this
    rw [← this, neg_neg]

/-- **2a. The defect is unchanged when both members are turned.** -/
theorem the_defect_is_unchanged_when_both_are_turned (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (z w : GaussianInt) : defect B (turnI * z) (turnI * w) = defect B z w := by
  simp only [defect_apply, turn_twice, map_neg, AddMonoidHom.neg_apply]
  abel

/-- **2b. Turning the first alone is turning the second alone with the sign changed.** -/
theorem turning_the_first_is_turning_the_second_with_the_sign_changed
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) (z w : GaussianInt) :
    defect B (turnI * z) w = -defect B z (turnI * w) := by
  simp only [defect_apply, turn_twice, map_neg, AddMonoidHom.neg_apply]
  abel

/-- A product with a number is the number's whole parts times the factor and its quarter turn. -/
theorem a_product_is_two_multiples (v b : GaussianInt) : v * b = b.re • v + b.im • (turnI * v) := by
  ext <;> simp [zsmul_eq_mul, turnI] <;> ring

/-- A Gaussian integer that is nought when multiplied by a nonzero whole number is nought. -/
theorem nought_when_multiplied_is_nought {n : ℤ} (hn : n ≠ 0) {v : GaussianInt} (h : n • v = 0) : v = 0 := by
  rw [zsmul_eq_mul] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exact (hn (by have := congrArg Zsqrtd.re h'; simpa using this)).elim
  · exact h'

/-- **3. Two checks at one pair of nonzero numbers give the shared turn.** No first-turn law is assumed. -/
theorem two_checks_at_one_pair_give_the_shared_turn (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : B (turnI * z) w = B z (turnI * w)) (h2 : B (turnI * z) (turnI * w) = -B z w) :
    ShareTheTurn B := by
  have d1 : defect B z w = 0 := by rw [defect_apply, h1, sub_self]
  have d2 : defect B z (turnI * w) = 0 := by rw [defect_apply, h2, turn_twice, map_neg, sub_self]
  have d3 : defect B (turnI * z) w = 0 := by
    rw [turning_the_first_is_turning_the_second_with_the_sign_changed, d2, neg_zero]
  have d4 : defect B (turnI * z) (turnI * w) = 0 := by
    rw [the_defect_is_unchanged_when_both_are_turned, d1]
  have second : ∀ x, defect B x w = 0 → defect B x (turnI * w) = 0 → ∀ b, defect B x (w * b) = 0 := by
    intro x e1 e2 b
    rw [a_product_is_two_multiples, map_add, map_zsmul, map_zsmul, e1, e2, smul_zero, smul_zero, add_zero]
  have first : ∀ a y, defect B (z * a) y = a.re • defect B z y + a.im • defect B (turnI * z) y := by
    intro a y
    show (defect B).flip y (z * a) = _
    rw [a_product_is_two_multiples, map_add, map_zsmul, map_zsmul]
    rfl
  have corners : ∀ a b, defect B (z * a) (w * b) = 0 := by
    intro a b
    rw [first, second z d1 d2 b, second (turnI * z) d3 d4 b, smul_zero, smul_zero, add_zero]
  intro x y
  have hNz : Zsqrtd.norm z ≠ 0 := fun h => hz (GaussianInt.norm_eq_zero.1 h)
  have hNw : Zsqrtd.norm w ≠ 0 := fun h => hw (GaussianInt.norm_eq_zero.1 h)
  have hx : z * (star z * x) = Zsqrtd.norm z • x := by
    rw [← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, zsmul_eq_mul]
  have hy : w * (star w * y) = Zsqrtd.norm w • y := by
    rw [← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, zsmul_eq_mul]
  have hc := corners (star z * x) (star w * y)
  rw [hx, hy, map_zsmul] at hc
  have hflip : defect B (Zsqrtd.norm z • x) y = Zsqrtd.norm z • defect B x y :=
    map_zsmul ((defect B).flip y) (Zsqrtd.norm z) x
  rw [hflip] at hc
  have h0 : defect B x y = 0 := nought_when_multiplied_is_nought hNz (nought_when_multiplied_is_nought hNw hc)
  exact sub_eq_zero.1 h0

/-- **4a. The shared turn gives both checks at every pair.** -/
theorem the_shared_turn_gives_both_checks_at_every_pair (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (h : ShareTheTurn B) (z w : GaussianInt) :
    B (turnI * z) w = B z (turnI * w) ∧ B (turnI * z) (turnI * w) = -B z w :=
  ⟨h z w, by rw [h z (turnI * w), turn_twice, map_neg]⟩

/-- **4b. At one pair of nonzero numbers the two checks are exactly the shared turn.** -/
theorem at_one_pair_of_nonzero_numbers_the_two_checks_are_the_shared_turn
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    (B (turnI * z) w = B z (turnI * w) ∧ B (turnI * z) (turnI * w) = -B z w) ↔ ShareTheTurn B :=
  ⟨fun h => two_checks_at_one_pair_give_the_shared_turn B hz hw h.1 h.2,
    fun h => the_shared_turn_gives_both_checks_at_every_pair B h z w⟩

/-- **5a. Re z Re w passes agreement at the reference and fails the half turn there, so it does not share the
turn.** -/
theorem the_first_control_passes_agreement_and_fails_the_half_turn :
    reRe (turnI * refNum) refNum = reRe refNum (turnI * refNum) ∧
    reRe (turnI * refNum) (turnI * refNum) ≠ -reRe refNum refNum ∧ ¬ ShareTheTurn reRe := by
  have hfail : reRe (turnI * refNum) (turnI * refNum) ≠ -reRe refNum refNum := by
    simp [reRe, turnI, refNum, Zsqrtd.ext_iff]
  refine ⟨?_, hfail, fun h => hfail (the_shared_turn_gives_both_checks_at_every_pair reRe h refNum refNum).2⟩
  simp [reRe, turnI, refNum]

/-- **5b. Re z Im w passes the half turn at the reference and fails agreement there, so it does not share the
turn.** -/
theorem the_second_control_passes_the_half_turn_and_fails_agreement :
    reIm (turnI * refNum) (turnI * refNum) = -reIm refNum refNum ∧
    reIm (turnI * refNum) refNum ≠ reIm refNum (turnI * refNum) ∧ ¬ ShareTheTurn reIm := by
  have hfail : reIm (turnI * refNum) refNum ≠ reIm refNum (turnI * refNum) := by
    simp [reIm, turnI, refNum, Zsqrtd.ext_iff]
  refine ⟨?_, hfail, fun h => hfail (h refNum refNum)⟩
  simp [reIm, turnI, refNum, Zsqrtd.ext_iff]

end APFBuilder.TwoChecks
