/-
APF Foundation Ledger — definition node (Sib, counting pass 3, 2026-12-11; not gated, not reviewed)
name: APFSib_TowerOfCountersByHalvesSignsInTheComplexNumbersAReadingsWindowTheDigitsOfTheStepCountAndEachLevelsTurn
title: The tower of counters by halves: signs in the complex numbers, a reading's window, the digits of the step count, and each level's turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: split out of counting pass 3's theorem file on 2026-12-11 (the author's word of 09:25, "lets get this all
 cleaned up"), so that definitions and theorems sit in separate files. Bodies unchanged; the pre-split copy is in
 this packet's Old/.
status: DEFINITIONS.
statement: sgn reads a reading as a sign in the complex numbers; window N zeta o t is a reading's window of N steps
 weighted by the powers of zeta; digit k t is digit k of the step count t; zeta k is the point of the circle at
 angle pi over 2 to the k.
note: Four definitions.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false

namespace APFSib.Tower

open Complex Finset

/-- A reading as a sign, in the complex numbers. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- A reading's window of `N`, weighted by the powers of `ζ`. -/
noncomputable def window (N : ℕ) (ζ : ℂ) (o : ℕ → Bool) (t : ℕ) : ℂ :=
  ∑ j ∈ range N, sgn (o (t + j)) * ζ ^ j

def digit (k t : ℕ) : Bool := decide ((t / 2 ^ k) % 2 = 1)

/-- The turn of level `k`: the point of the circle at angle pi over `2 ^ k`. -/
noncomputable def zeta (k : ℕ) : Circle := Circle.exp (Real.pi / 2 ^ k)

end APFSib.Tower
