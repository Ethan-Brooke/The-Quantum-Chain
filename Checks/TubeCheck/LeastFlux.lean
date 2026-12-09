import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFSib.LeastFlux

/-- Odd: a quarter turn one way or the other. -/
def odd (c : ZMod 4) : Bool := c == 1 || c == 3

/-- A period-two flux pattern is four loop counts `(a, b, c, d)`, one for each square of a two-by-two cell.
Mixed: some squares odd and some not, MSG 243's condition for the complex unit on this family. -/
def mixed (a b c d : ZMod 4) : Bool := (odd a || odd b || odd c || odd d) && !(odd a && odd b && odd c && odd d)

/-- The price under A2: one record for each square that carries a loop. -/
def price (a b c d : ZMod 4) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1) + (if d = 0 then 0 else 1)

/-- One odd square and the rest nought: the tube form at one of the four squares of the cell, in either hand. -/
@[reducible] def oneOddSquare (a b c d : ZMod 4) : Prop :=
  (odd a ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ odd b ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ odd c ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ odd d)

theorem four : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

/-- 1. **Nothing at price nought keeps the unit**: every mixed pattern costs at least one. -/
theorem a_mixed_pattern_costs_at_least_one (a b c d : ZMod 4) (h : mixed a b c d = true) :
    1 ≤ price a b c d := by
  rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
    rcases four c with rfl | rfl | rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
    revert h <;> decide

/-- 2. **The cheapest mixed patterns are one odd square, the rest nought**: the tube form, up to which square of
the cell it sits on (a translation) and the hand (count one or three). -/
theorem the_cheapest_mixed_patterns_are_one_odd_square (a b c d : ZMod 4) :
    (mixed a b c d = true ∧ price a b c d = 1) ↔ oneOddSquare a b c d := by
  rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
    rcases four c with rfl | rfl | rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
    simp only [oneOddSquare] <;> decide

end APFSib.LeastFlux
