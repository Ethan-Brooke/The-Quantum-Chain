/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheLocalityForOrientedSquareReadings
title: Locality in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Locality143.lean and its original source and build records.
statement: Defines locality data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_sign_probe_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Locality143

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFOne.Quarter APFSib.Links

open Native142 (combine next)

open SignProbe143 (seed value)

open Trial142 (clock)

def live : Nat → V3 → Bool
  | 0,p => decide (p = Pickup142.point)
  | n+1,p => live n (behind (clock n+1) p) || live n (ahead (clock n+1) p)

/-- Only the second-axis link carries phase in the planar representative. -/
def near (i : Fin 3) (p : V3) :=
  decide (i ≠ 1 ∨ (-1 ≤ p.x ∧ p.x ≤ 2 ∧ 1 ≤ p.y ∧ p.y ≤ 4))

def inside : Nat → V3 → Bool
  | 0,_ => true
  | n+1,p =>
    let i := clock n+1
    let b := behind i p
    let a := ahead i p
    inside n b && inside n a && (!live n b || near i b) && (!live n a || near i p)

end Seeker.Locality143
