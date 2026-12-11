/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_which_axis_is_the_middle_one
title: No order of the axes both reads the same backwards and is the same after the three-fold turn of the grid; and the plain part of the numbers multiplied there and back is the same whichever axis is the middle one
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TurnRule3 (the four-part numbers and their product, pass 61). The author's "Proceed"
 of 2026-11-19 13:51 HST. The question "which axis is the middle one" is what pass 74 left open.
consumes_inputs: none.
statement: (no_order_reads_the_same_backwards_and_is_the_same_after_the_three_fold_turn) an order of the
 axes is a list without end in both directions, saying which of the three axes each record is along.
 Suppose it reads the same backwards from some record, and suppose it is itself again, some records on,
 with every axis replaced by the next. That cannot be.
 (the_plain_part_there_and_back_is_the_same_whichever_axis_is_the_middle) take a number with a plain part
 and a part along the first axis, one with a plain part and a part along the second, one with a plain
 part and a part along the third. Multiply them there and back, in each of the three orders that have a
 different axis in the middle. The plain part of the product is the same in all three: the product, over
 the three axes, of the square of the plain part less the square of the other part.
 (round_and_round_one_way_and_the_other_differ) multiplied once round one way, the plain part is the
 product of the three plain parts less the product of the three other parts; round the other way, it is
 the product of the three plain parts plus the product of the three other parts.
reading: a record along an axis, on a wave of a set length, multiplies the wave's two-part number by a
 number with a plain part and a part along that axis. The plain part of the product over a cycle sets how
 far the wave turns in a cycle, and so how fast it goes. On that reading, which is by hand and not in
 this file: taken there and back, every wave goes as fast whichever axis is the middle one; taken round
 and round, a wave and the same wave going the other way do not go equally fast.
not_claimed: the reading above, in Lean: there is no wave of a set length in this file. That the axes are
 taken there and back. Which axis is the middle one: the first theorem says the grid's turns cannot pick
 it, and nothing here picks it. That the two-part number a wave carries is the same whichever axis is the
 middle one: by machine it is not, at second order.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem no_order_reads_the_same_backwards_and_is_the_same_after_the_three_fold_turn
    (w : ℤ → Fin 3) (c m : ℤ) (hR : ∀ t, w (c - t) = w t) (hT : ∀ t, w (t + m) = w t + 1) : False := by
  have h1 : w (c - m) = w m := hR m
  have h2 : w m = w 0 + 1 := by simpa using hT 0
  have h3 : w c = w (c - m) + 1 := by simpa using hT (c - m)
  have h4 : w c = w 0 := by simpa using hR 0
  rw [h1, h2, h4] at h3
  revert h3
  generalize w 0 = a
  revert a
  decide

theorem the_plain_part_there_and_back_is_the_same_whichever_axis_is_the_middle
    (cx sx cy sy cz sz : ℤ) :
    (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cz, 0, 0, sz⟩
        (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) ∧
      (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cx, sx, 0, 0⟩
        (qmul ⟨cz, 0, 0, sz⟩ ⟨cy, 0, sy, 0⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) ∧
      (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ (qmul ⟨cy, 0, sy, 0⟩
        (qmul ⟨cx, sx, 0, 0⟩ ⟨cz, 0, 0, sz⟩))))).r =
        (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) * (cz ^ 2 - sz ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [qmul] <;> ring

theorem round_and_round_one_way_and_the_other_differ (cx sx cy sy cz sz : ℤ) :
    (qmul ⟨cx, sx, 0, 0⟩ (qmul ⟨cy, 0, sy, 0⟩ ⟨cz, 0, 0, sz⟩)).r = cx * cy * cz - sx * sy * sz ∧
      (qmul ⟨cz, 0, 0, sz⟩ (qmul ⟨cy, 0, sy, 0⟩ ⟨cx, sx, 0, 0⟩)).r = cx * cy * cz + sx * sy * sz := by
  refine ⟨?_, ?_⟩ <;> simp only [qmul] <;> ring

end APFPaper6.TurnRule3
