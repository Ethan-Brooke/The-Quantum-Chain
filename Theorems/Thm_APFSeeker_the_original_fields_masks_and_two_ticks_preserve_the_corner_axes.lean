/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_fields_masks_and_two_ticks_preserve_the_corner_axes
title: Both spatial relay directions and all three kinds of making preserve the corner axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 on joint readings, the original two-way relay, the grid and its three native masks.
status: Original-world field invariant, on the stated input fields.
statement: Advancing either native clock sends the integer offset to its successor. Any native making leaves the offset available.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheIntegerAxesOfTheFourOriginalCorners
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace Seeker.Phase126

theorem zero (b : Bool) : axis b zeroJ := by cases b <;> simp [axis,zeroJ]

theorem single (p q : V3) (t : ℤ) (J : TwoWays.Joint2)
    (h : axis (band (t - height p - height q)) J) : Valid t (onlyAtJ p q J) := by
  intro x y
  by_cases hx : x = p <;> by_cases hy : y = q
  · subst x; subst y; simpa [onlyAtJ] using h
  all_goals simpa [onlyAtJ,hx,hy] using zero (band (t - height x - height y))

theorem bandFlip (r : ℤ) : band (r+2) = !(band r) := by
  by_cases h : r % 4 < 2
  · have k : ¬ (r+2)%4 < 2 := by omega
    simp [band,h,k]
  · have k : (r+2)%4 < 2 := by omega
    simp [band,h,k]

private theorem aheadH (k : Fin 3) (q : V3) : height (MarkGrid.ahead k q) = height q + 1 := by
  fin_cases k <;> simp [MarkGrid.ahead,height] <;> ring

private theorem behindH (k : Fin 3) (q : V3) : height (MarkGrid.behind k q) = height q - 1 := by
  fin_cases k <;> simp [MarkGrid.behind,height] <;> ring

private theorem swap (b : Bool) (J : TwoWays.Joint2) (h : axis b J) : axis b (swapJ J) := by
  cases b <;> obtain ⟨h1,h2,h3,h4⟩ := h <;> simp [axis,swapJ, *]

private theorem relay (b : Bool) (a c : TwoWays.Joint2) (ha : axis b a) (hc : axis (!b) c) :
    axis b (gather a.1 c.1,gather a.2 c.2) := by
  cases b <;> obtain ⟨a1,a2,a3,a4⟩ := ha <;> obtain ⟨c1,c2,c3,c4⟩ := hc <;>
    simp_all [axis,gather,MarkWorld.relay]

private theorem incoming (d : ℤ) : band (d-1) = !(band (d+1)) := by
  have h := bandFlip (d-1)
  rw [show d-1+2 = d+1 by ring] at h
  simp [h]

theorem second (t : ℤ) (F : JField) (h : Valid t F) (k : Fin 3) :
    Valid (t+1) (tickSecond k F) := by
  intro p q
  have lo := h p (MarkGrid.behind k q)
  have hi := h p (MarkGrid.ahead k q)
  rw [behindH,show t - height p - (height q - 1) = t+1-height p-height q by ring] at lo
  rw [aheadH,show t - height p - (height q + 1) = (t-height p-height q)-1 by ring,
    incoming,show (t-height p-height q)+1 = t+1-height p-height q by ring] at hi
  exact relay _ _ _ lo hi

theorem first (t : ℤ) (F : JField) (h : Valid t F) (k : Fin 3) :
    Valid (t+1) (tickFirst k F) := by
  intro p q
  have lo := h (MarkGrid.behind k p) q
  have hi := h (MarkGrid.ahead k p) q
  rw [behindH,show t-(height p-1)-height q = t+1-height p-height q by ring] at lo
  rw [aheadH,show t-(height p+1)-height q = (t-height p-height q)-1 by ring,
    incoming,show (t-height p-height q)+1 = t+1-height p-height q by ring] at hi
  exact swap _ _ (relay _ _ _ (swap _ _ lo) (swap _ _ hi))

theorem madeFirst (t : ℤ) (F : JField) (h : Valid t F) (p : V3) (s : Bool) :
    Valid t (madeFirstF p s F) := by
  intro x y
  by_cases e : x = p
  · subst x
    rw [madeFirstF,if_pos rfl]
    have hc := h p y
    generalize band (t-height p-height y) = b at hc ⊢
    cases b <;> cases s <;> obtain ⟨h1,h2,h3,h4⟩ := hc <;> simp [axis,TwoWays.gainFirst, *]
  · simpa [madeFirstF,e] using zero (band (t-height x-height y))

theorem madeSecond (t : ℤ) (F : JField) (h : Valid t F) (q : V3) (s : Bool) :
    Valid t (madeSecondF q s F) := by
  intro x y
  by_cases e : y = q
  · subst y
    rw [madeSecondF,if_pos rfl]
    have hc := h x q
    generalize band (t-height x-height q) = b at hc ⊢
    cases b <;> cases s <;> obtain ⟨h1,h2,h3,h4⟩ := hc <;>
      simp [axis,TwoWays.gainSecond,MarkWorld.partOn, *]
  · simpa [madeSecondF,e] using zero (band (t-height x-height y))

theorem madePair (t : ℤ) (F : JField) (h : Valid t F) (p : V3) (s : Bool) :
    Valid t (madePairF p s F) := by
  apply single
  have hc := h p p
  generalize band (t-height p-height p) = b at hc ⊢
  cases b <;> cases s <;> obtain ⟨h1,h2,h3,h4⟩ := hc <;> simp [axis,gainPair, *]

end Seeker.Phase126
