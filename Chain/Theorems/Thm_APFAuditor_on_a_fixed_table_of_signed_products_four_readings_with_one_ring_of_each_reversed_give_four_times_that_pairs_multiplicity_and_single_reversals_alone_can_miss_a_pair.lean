/-
name: APFAuditor_on_a_fixed_table_of_signed_products_four_readings_with_one_ring_of_each_reversed_give_four_times_that_pairs_multiplicity_and_single_reversals_alone_can_miss_a_pair
title: On a fixed table of signed products, four readings with one ring of each reversed give four times that pair's multiplicity, and single reversals alone can miss a pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. four: the reading at the start, less the two with one ring reversed, with the one where both are reversed, is four times the multiplicity of that pair.
 2. equal, once: if the readings do not depend on which ring of each is reversed, every pair has one multiplicity; and if the start is the product of the two numbers of rings, it is one.
 3. blind: a table with two pairs doubled and two missing is not told from the full one by any single reversal, and is told by a double one.
note: A test of a candidate. The incidence is taken fixed, and the reversals independent. That they can be made, and at what price, is not said. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ATableOfPairMultiplicitiesReadWithSignsAndOneRingReversed

set_option autoImplicit false

namespace APFAuditor.Pairs298

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem four (w : A → B → ℤ) (i : A) (j : B) :
    read w pos pos - read w (flip i) pos - (read w pos (flip j) - read w (flip i) (flip j)) =
    4 * w i j := by
  unfold read
  simp only [← Finset.sum_sub_distrib]
  have f (a : A) (b : B) :
      w a b * pos a * pos b - w a b * flip i a * pos b -
        (w a b * pos a * flip j b - w a b * flip i a * flip j b) =
      if a = i then (if b = j then 4 * w a b else 0) else 0 := by
    by_cases x : a = i <;> by_cases y : b = j <;> simp [pos, flip, x, y]
    ring
  simp_rw [f]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ h; simp [h]
  · simp

/-- No calibration is needed to get uniform multiplicity.
These are comparisons on fixed wiring, not simultaneous renamings of wiring. -/
theorem equal (w : A → B → ℤ)
    (r : ∀ i k, read w (flip i) pos = read w (flip k) pos)
    (c : ∀ j l, read w pos (flip j) = read w pos (flip l))
    (p : ∀ i j k l, read w (flip i) (flip j) = read w (flip k) (flip l))
    (i : A) (j : B) (k : A) (l : B) : w i j = w k l := by
  have h := four w i j
  rw [r i k,c j l,p i j k l,four] at h
  omega

theorem once (w : A → B → ℤ)
    (r : ∀ i k, read w (flip i) pos = read w (flip k) pos)
    (c : ∀ j l, read w pos (flip j) = read w pos (flip l))
    (p : ∀ i j k l, read w (flip i) (flip j) = read w (flip k) (flip l))
    (start : read w pos pos = (Fintype.card A : ℤ) * Fintype.card B)
    (i : A) (j : B) : w i j = 1 := by
  have e : w = fun _ _ => w i j := funext fun k => funext fun l => equal w r c p k l i j
  rw [e] at start
  have na : (Fintype.card A : ℤ) ≠ 0 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨i⟩)
    omega
  have nb : (Fintype.card B : ℤ) ≠ 0 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty B from ⟨j⟩)
    omega
  apply mul_left_cancel₀ (mul_ne_zero na nb)
  simp only [read,pos,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at start
  linear_combination start

theorem blind :
    read diag pos pos = read grid pos pos ∧
    (∀ i, read diag (flip i) pos = read grid (flip i) pos) ∧
    (∀ j, read diag pos (flip j) = read grid pos (flip j)) ∧
    read diag (flip true) (flip true) = 4 ∧
    read grid (flip true) (flip true) = 0 := by decide

end APFAuditor.Pairs298
