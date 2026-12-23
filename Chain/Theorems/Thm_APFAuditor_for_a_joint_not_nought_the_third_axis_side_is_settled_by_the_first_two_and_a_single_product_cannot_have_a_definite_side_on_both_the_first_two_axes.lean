/-
name: APFAuditor_for_a_joint_not_nought_the_third_axis_side_is_settled_by_the_first_two_and_a_single_product_cannot_have_a_definite_side_on_both_the_first_two_axes
title: For a joint not nought the third axis side is settled by the first two, and a single product cannot have a definite side on both the first two axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (264 and 265), Closet branches auditor/264-56ee33d1 and auditor/265-6885e33d, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A joint that is not nought has at most one definite side, and stays not nought through either relay.
 2. With definite sides on the first two axes, the third is exclusive-or of them on the product, and the reverse on the opposite
    pairing.
 3. One product of two numbers with a definite side on the first axis and on the second is nought. So the two-axis test needs a
    joint of more than one term.
note: On builder 600, the corner taken in place. No duty to read a joint along a second or third axis at one place is found on file. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AJointWhoseTwoDiagonalsHaveEqualProductsOfSizes
import Theorems.Thm_APFBuilder_along_three_axes_the_number_of_sides_opposed_is_odd_on_the_product_and_even_on_the_opposite_pairing
import Definitions.Def_APFBuilder_TheCommonCornerForTheOppositePairingAndAJointWhollyOnOneSide

set_option autoImplicit false

namespace Auditor265

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open Builder.ThreeSides600

theorem unique_side {J : Joint2} (h : J ≠ zeroJ) {s t : Bool} (a : wholly s J) (b : wholly t J) : s = t := by
  obtain ⟨⟨p,q,r,u⟩,⟨l,m,n,o⟩⟩ := J
  cases s <;> cases t <;> first | rfl | exfalso
  all_goals
    apply h
    simp only [wholly, gainPair, zeroJ, Bool.not_true, Bool.not_false, Prod.mk.injEq, Num4.mk.injEq] at a b ⊢
    exact by tauto

theorem next_live (J : Joint2) (h : J ≠ zeroJ) : nextJ J ≠ zeroJ ∧ nextOpp J ≠ zeroJ := by
  obtain ⟨⟨p,q,r,u⟩,⟨l,m,n,o⟩⟩ := J
  constructor <;> intro z <;> apply h <;>
    simp only [zeroJ, nextJ, APFPaper6.MarkWorld.relay, nextOpp, actFirst, actSecond, opOn, nadd, cmul,
      Prod.mk.injEq, Num4.mk.injEq] at z ⊢ <;>
    obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,i⟩⟩ := z <;>
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> linarith

theorem parity (J : Joint2) (h : J ≠ zeroJ) (s t u : Bool) (a : wholly s J) :
    (wholly t (nextJ J) → (wholly u (nextJ (nextJ J)) ↔ u = xor s t)) ∧
    (wholly t (nextOpp J) → (wholly u (nextOpp (nextOpp J)) ↔ u = !(xor s t))) := by
  constructor
  · intro b
    have p := on_the_product_the_number_opposed_is_odd s t J a b
    exact ⟨fun c => unique_side (next_live _ (next_live J h).1).1 c p, fun e => e.symm ▸ p⟩
  · intro b
    have p := on_the_opposite_pairing_the_number_opposed_is_even s t J a b
    exact ⟨fun c => unique_side (next_live _ (next_live J h).2).2 c p, fun e => e.symm ▸ p⟩

theorem elementary (a b : Num4) : balanced (pairOf a b) := by
  simp only [balanced, pairOf, cmul]
  ring

private theorem vanish (a b : ℤ) (h : a^2 + b^2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

private theorem empty_row (J : Joint2) (s : Bool) (p : balanced J) (h : wholly s J) :
    J.1 = ⟨0,0,0,0⟩ ∨ J.2 = ⟨0,0,0,0⟩ := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,l⟩⟩ := J
  simp only [balanced] at p
  cases s <;> simp [wholly, gainPair, zeroJ] at h
  · obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul] at p
    rcases mul_eq_zero.mp p.symm with u | u
    · obtain ⟨rfl,rfl⟩ := vanish _ _ u; exact .inl rfl
    · obtain ⟨rfl,rfl⟩ := vanish _ _ u; exact .inr rfl
  · obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul] at p
    rcases mul_eq_zero.mp p with u | u
    · obtain ⟨rfl,rfl⟩ := vanish _ _ u; exact .inl rfl
    · obtain ⟨rfl,rfl⟩ := vanish _ _ u; exact .inr rfl

/-- A single decomposable entry cannot meet the two-axis antecedent nontrivially. -/
theorem needs_joint (J : Joint2) (s t : Bool) (p : balanced J) (h : wholly s J)
    (k : wholly t (nextJ J) ∨ wholly t (nextOpp J)) : J = zeroJ := by
  have v := empty_row J s p h
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,l⟩⟩ := J
  rcases v with v | v <;> rcases k with k | k <;> cases t <;>
    simp only [wholly, gainPair, Bool.not_true, Bool.not_false, zeroJ, nextJ, APFPaper6.MarkWorld.relay,
      nextOpp, actFirst, actSecond, opOn, nadd, cmul, Prod.mk.injEq, Num4.mk.injEq] at v k ⊢ <;>
    obtain ⟨v1,v2,v3,v4⟩ := v <;>
    obtain ⟨⟨h1,h2,h3,h4⟩,⟨h5,h6,h7,h8⟩⟩ := k <;>
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> first | assumption | linarith

end Auditor265
