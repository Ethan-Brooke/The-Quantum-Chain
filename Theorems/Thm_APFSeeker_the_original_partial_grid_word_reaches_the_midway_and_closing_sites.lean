/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_partial_grid_word_reaches_the_midway_and_closing_sites
title: The midpoint and final positive sides are open on the original two-way grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original mark relay, two-place grid and the partial setting in Paper 5's composite example.
status: Exact field calculation on the jointly localized first positive slice.
statement: The midway upper part is four, the final upper part is minus eight imaginary and its closing projected weight is sixty-four.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOriginalFieldAlongThePartialWord
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TubeForm (vadd)

namespace Seeker.Field125

private theorem addZero (q : V3) : vadd ⟨0,0,0⟩ q = q := by
  cases q
  simp [vadd]

private theorem addInj (a b q : V3) : vadd a q = vadd b q ↔ a = b := by
  cases a
  cases b
  simp [vadd]

private theorem aheadAdd (k : Fin 3) (v q : V3) :
    MarkGrid.ahead k (vadd v q) = vadd (MarkGrid.ahead k v) q := by
  fin_cases k <;> simp [MarkGrid.ahead,vadd,add_assoc,add_comm,add_left_comm]

private theorem behindAdd (k : Fin 3) (v q : V3) :
    MarkGrid.behind k (vadd v q) = vadd (MarkGrid.behind k v) q := by
  fin_cases k <;> simp [MarkGrid.behind,vadd,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

private theorem startRow (p q v : V3) :
    onlyAtJ p q projected p (vadd v q) = onlyAtJ ⟨0,0,0⟩ ⟨0,0,0⟩ projected ⟨0,0,0⟩ v := by
  have eq : vadd v q = q ↔ v = ⟨0,0,0⟩ := by simpa only [addZero] using addInj v ⟨0,0,0⟩ q
  simp [onlyAtJ,eq]

private theorem tickRow (k : Fin 3) (p q : V3) (F G : JField)
    (row : ∀ v, F p (vadd v q) = G ⟨0,0,0⟩ v) (v : V3) :
    tickSecond k F p (vadd v q) = tickSecond k G ⟨0,0,0⟩ v := by
  simp only [tickSecond,MarkGrid.tickField,behindAdd,aheadAdd,row]

private theorem madeRow (p q a : V3) (F G : JField)
    (row : ∀ v, F p (vadd v q) = G ⟨0,0,0⟩ v) (v : V3) :
    madeSecondF (vadd a q) true F p (vadd v q) = madeSecondF a true G ⟨0,0,0⟩ v := by
  simp only [madeSecondF,addInj,row]

private theorem shiftedMid (q : V3) : vadd (mid ⟨0,0,0⟩) q = mid q := by
  rw [mid,← aheadAdd,addZero]
  rfl

theorem midValue (p q : V3) :
    first (onlyAtJ p q projected) p (mid q) = projected := by
  have atMid := tickRow 1 p q _ _ (startRow p q) (mid ⟨0,0,0⟩)
  rw [shiftedMid] at atMid
  exact atMid.trans (by decide)

theorem midOpen (p q : V3) : openSecondAt (mid q) true (first (onlyAtJ p q projected)) := by
  refine ⟨p,?_⟩
  rw [midValue]
  exact Or.inl (Or.inl (by decide))

private theorem atOrigin :
    beforeClose ⟨0,0,0⟩ (onlyAtJ ⟨0,0,0⟩ ⟨0,0,0⟩ projected) ⟨0,0,0⟩ ⟨0,0,0⟩ =
      (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) := by decide

theorem lastValue (p q : V3) : beforeClose q (onlyAtJ p q projected) p q =
    (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) := by
  have cut := madeRow p q (mid ⟨0,0,0⟩) _ _ (tickRow 1 p q _ _ (startRow p q))
  rw [shiftedMid] at cut
  have reached := tickRow 0 p q _ _ (tickRow 2 p q _ _ (tickRow 1 p q _ _
    (tickRow 0 p q _ _ (tickRow 2 p q _ _ cut)))) ⟨0,0,0⟩
  rw [addZero] at reached
  exact reached.trans atOrigin

theorem lastOpen (p q : V3) : openSecondAt q true (beforeClose q (onlyAtJ p q projected)) := by
  refine ⟨p,?_⟩
  rw [lastValue]
  exact Or.inl (Or.inr (by decide))

theorem weight (p q : V3) :
    TwoWays.jweight ((madeSecondF q true (beforeClose q (onlyAtJ p q projected))) p q) = 64 := by
  rw [madeSecondF,if_pos rfl,lastValue]
  decide

end Seeker.Field125
