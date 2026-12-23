/-
name: APFBuilder_along_three_axes_the_number_of_sides_opposed_is_odd_on_the_product_and_even_on_the_opposite_pairing
title: Along three axes, the number of sides opposed is odd on the product and even on the opposite pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/600 (MSG builder 600), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For a joint wholly on one side of the pair's mark along the reading axis and along the next, the third side is fixed.
 2. On the product the number of sides opposed is odd. On the opposite pairing it is even.
 3. So a pair opposed along all three axes is there on the product (the tied pair) and not on the opposite pairing, and a
    pair alike along all three is there on the opposite pairing and not on the product (row 2631).
note: The corner is taken in place, both ways at one place. It is not said of steps along the grid. An equivalent form of the choice in P10, not a source for it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheCommonCornerForTheOppositePairingAndAJointWhollyOnOneSide

set_option autoImplicit false

namespace Builder.ThreeSides600

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open APFOne.WalkPartner (cj)

/-- **1. On a pair it is the opposite pair of the two ways' relayed numbers.** -/
theorem the_opposite_corner_on_a_pair (a b : Num4) :
    nextOpp (pairOf a (cj b)) = pairOf (APFPaper6.MarkWorld.relay a) (cj (APFPaper6.MarkWorld.relay b)) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [nextOpp, actFirst, actSecond, opOn, nadd, cmul, pairOf, cj, APFPaper6.MarkWorld.relay] <;> ring

/-- 1b. It adds. -/
theorem the_opposite_corner_adds (J K : Joint2) : nextOpp (jadd J K) = jadd (nextOpp J) (nextOpp K) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [nextOpp, actFirst, actSecond, opOn, nadd, cmul, jadd] <;> ring

/-- **2. On the product: the third side is alike exactly when the first two differ.** So the number of "opposed" is
odd. -/
theorem on_the_product_the_number_opposed_is_odd (s t : Bool) (J : Joint2) (h : wholly s J)
    (k : wholly t (nextJ J)) : wholly (xor s t) (nextJ (nextJ J)) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, l⟩⟩ := J
  cases s <;> cases t <;>
    simp only [wholly, gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay, Bool.not_true, Bool.not_false, Bool.xor_true,
      Bool.xor_false, Prod.mk.injEq, Num4.mk.injEq] at h k ⊢ <;>
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ := h <;>
    obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7, k8⟩⟩ := k <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> first | trivial | linarith

/-- **3. On the opposite pairing: the third side is alike exactly when the first two agree.** So the number of
"opposed" is even. -/
theorem on_the_opposite_pairing_the_number_opposed_is_even (s t : Bool) (J : Joint2) (h : wholly s J)
    (k : wholly t (nextOpp J)) : wholly (!(xor s t)) (nextOpp (nextOpp J)) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, l⟩⟩ := J
  cases s <;> cases t <;>
    simp only [wholly, gainPair, zeroJ, nextOpp, actFirst, actSecond, opOn, nadd, cmul, Bool.not_true, Bool.not_false,
      Bool.xor_true, Bool.xor_false, Prod.mk.injEq, Num4.mk.injEq] at h k ⊢ <;>
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ := h <;>
    obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7, k8⟩⟩ := k <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> first | trivial | linarith

/-- **4. Opposed along all three axes:** the tied pair is, on the product; on the opposite pairing nothing is. -/
theorem opposed_along_all_three :
    (wholly false singlet ∧ wholly false (nextJ singlet) ∧ wholly false (nextJ (nextJ singlet))) ∧
      ∀ J, wholly false J → wholly false (nextOpp J) → wholly false (nextOpp (nextOpp J)) → J = zeroJ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [wholly, gainPair, singlet, zeroJ]
  · simp [wholly, gainPair, singlet, zeroJ, nextJ, APFPaper6.MarkWorld.relay]
  · simp [wholly, gainPair, singlet, zeroJ, nextJ, APFPaper6.MarkWorld.relay]
  · rintro ⟨⟨a, b, c, d⟩, ⟨e, f, g, l⟩⟩ h k m
    simp only [wholly, gainPair, zeroJ, nextOpp, actFirst, actSecond, opOn, nadd, cmul, Bool.not_false,
      Prod.mk.injEq, Num4.mk.injEq] at h k m ⊢
    obtain ⟨⟨h1, h2, -, -⟩, ⟨-, -, h7, h8⟩⟩ := h
    obtain ⟨⟨k1, k2, -, -⟩, ⟨-, -, k7, k8⟩⟩ := k
    obtain ⟨⟨m1, m2, -, -⟩, ⟨-, -, m7, m8⟩⟩ := m
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

/-- **5. Alike along all three axes:** a pair is, on the opposite pairing; on the product nothing is (row 2631). -/
theorem alike_along_all_three :
    (alikePair ≠ zeroJ ∧ wholly true alikePair ∧ wholly true (nextOpp alikePair) ∧
        wholly true (nextOpp (nextOpp alikePair))) ∧
      ∀ J, wholly true J → wholly true (nextJ J) → wholly true (nextJ (nextJ J)) → J = zeroJ := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [alikePair, zeroJ]
  · simp [wholly, gainPair, alikePair, zeroJ]
  · simp [wholly, gainPair, alikePair, zeroJ, nextOpp, actFirst, actSecond, opOn, nadd, cmul]
  · simp [wholly, gainPair, alikePair, zeroJ, nextOpp, actFirst, actSecond, opOn, nadd, cmul]
  · rintro ⟨⟨a, b, c, d⟩, ⟨e, f, g, l⟩⟩ h k m
    simp only [wholly, gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay, Bool.not_true,
      Prod.mk.injEq, Num4.mk.injEq] at h k m ⊢
    obtain ⟨⟨-, -, h3, h4⟩, ⟨h5, h6, -, -⟩⟩ := h
    obtain ⟨⟨-, -, k3, k4⟩, ⟨k5, k6, -, -⟩⟩ := k
    obtain ⟨⟨-, -, m3, m4⟩, ⟨m5, m6, -, -⟩⟩ := m
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

end Builder.ThreeSides600
