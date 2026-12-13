/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_TheProbeForPerpendicularStripReading
title: Probe in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Probe148.lean and its original source and build records.
statement: Defines probe data for perpendicular strip reading, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Probe148

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.MarkGrid APFSib.Links Seeker.Native142

open APFOne.TicksBeforePair (site)

/-- The first complex column has real and imaginary parts divisible by four.
Its sum modulo eight records the parity of the number of four-unit contributions. -/
def pairCount (a b count : ℤ) : Prop :=
  a % 4 = 0 ∧ b % 4 = 0 ∧ (a + b) % 8 = count % 8

def counts (j : Joint2) (u v : ℤ) : Prop :=
  pairCount j.1.r j.1.x u ∧ pairCount j.2.r j.2.x v

/-- Unweighted counts in the first column of the original seed and its two predecessors. -/
def pathCounts : Nat → V3 → ℤ × ℤ
  | 0,p => if p = site then (0,4) else (0,0)
  | n+1,p =>
    let a := pathCounts n (behind (axis n) p)
    let b := pathCounts n (ahead (axis n) p)
    (a.1+a.2,b.1+b.2)

end Seeker.Probe148
