/-
name: APFAuditor_ATableOfPairMultiplicitiesReadWithSignsAndOneRingReversed
title: A table of pair multiplicities read with signs, and one ring reversed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 read: the sum over all pairs of the multiplicity and the two signs. pos, flip: no ring reversed, and one ring reversed. diag, grid: two tables with the same margins.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace APFAuditor.Pairs298

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def read (w : A → B → ℤ) (x : A → ℤ) (y : B → ℤ) :=
  ∑ a, ∑ b, w a b * x a * y b

def pos {D : Type} : D → ℤ := fun _ => 1

def flip {D : Type} [DecidableEq D] (i : D) : D → ℤ := fun j => if j = i then -1 else 1

/-- Same two source sizes, four total incidences and balanced margins.
The all-positive and both sets of single flips cannot tell these apart. -/
def diag (i j : Bool) : ℤ := if i = j then 2 else 0

def grid (_ _ : Bool) : ℤ := 1

end APFAuditor.Pairs298
