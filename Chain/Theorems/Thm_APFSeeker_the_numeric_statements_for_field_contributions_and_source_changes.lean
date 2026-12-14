/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_numeric_statements_for_field_contributions_and_source_changes
title: Numeric in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Numeric158.lean and its original source and build records.
statement: Two actual first-way preparation laps, then the unchanged 24 flight ticks. The component order is the native joint order at the fixed remote writer.
-/
import Definitions.Def_APFSeeker_TheNumericForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.TwoHomes145 (remote)

open Seeker.Field134 (many basis flight out)

open Seeker.Signal152 (delivered)

namespace Seeker.Numeric158

private theorem fromParents (k : Nat) (s : Bool) (p : V3) (lo hi : Num4)
    (L : flight k (basis s) (MarkGrid.behind ⟨(k+1)%3,Nat.mod_lt _ (by decide)⟩ p) = lo)
    (H : flight k (basis s) (MarkGrid.ahead ⟨(k+1)%3,Nat.mod_lt _ (by decide)⟩ p) = hi) :
    flight (k+1) (basis s) p = combine lo hi := by
  change combine _ _ = combine lo hi
  rw [L,H]

private theorem explicitParents (k : Nat) (s : Bool) (p pl ph : V3) (lo hi : Num4)
    (plok : MarkGrid.behind ⟨(k+1)%3,Nat.mod_lt _ (by decide)⟩ p = pl)
    (phok : MarkGrid.ahead ⟨(k+1)%3,Nat.mod_lt _ (by decide)⟩ p = ph)
    (L : flight k (basis s) pl = lo) (H : flight k (basis s) ph = hi) :
    flight (k+1) (basis s) p = combine lo hi :=
  fromParents k s p lo hi (plok ▸ L) (phok ▸ H)

-- BEGIN generated predecessor certificate
private theorem c4_m5_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨-5,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨-5,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_1 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_3 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_5 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_0_7 (s : Bool) :
    flight 4 (basis s) ⟨-5,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_1 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_3 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_5 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_2_7 (s : Bool) :
    flight 4 (basis s) ⟨-5,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_1 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_3 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_5 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m5_4_7 (s : Bool) :
    flight 4 (basis s) ⟨-5,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨-3,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨-3,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_1 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_3 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_5 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_0_7 (s : Bool) :
    flight 4 (basis s) ⟨-3,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_1 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_3 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_5 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_2_7 (s : Bool) :
    flight 4 (basis s) ⟨-3,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_1 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_3 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_5 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m3_4_7 (s : Bool) :
    flight 4 (basis s) ⟨-3,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨-1,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,-1⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,1,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,1⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨-1,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,-1⟩ = (if s then ⟨0,-1,-1,0⟩ else ⟨-1,0,0,-1⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_1 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,1⟩ = (if s then ⟨-1,0,0,-1⟩ else ⟨0,1,1,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_3 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_5 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_0_7 (s : Bool) :
    flight 4 (basis s) ⟨-1,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,-1⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_1 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,1⟩ = (if s then ⟨0,1,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_3 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_5 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_2_7 (s : Bool) :
    flight 4 (basis s) ⟨-1,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_1 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_3 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_5 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_m1_4_7 (s : Bool) :
    flight 4 (basis s) ⟨-1,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨1,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,-1⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,1⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,1,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨1,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨1,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨1,0,-1⟩ = (if s then ⟨1,0,0,1⟩ else ⟨0,-1,-1,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_1 (s : Bool) :
    flight 4 (basis s) ⟨1,0,1⟩ = (if s then ⟨0,1,1,0⟩ else ⟨1,0,0,1⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_3 (s : Bool) :
    flight 4 (basis s) ⟨1,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_5 (s : Bool) :
    flight 4 (basis s) ⟨1,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_0_7 (s : Bool) :
    flight 4 (basis s) ⟨1,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨1,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨1,2,-1⟩ = (if s then ⟨0,1,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_1 (s : Bool) :
    flight 4 (basis s) ⟨1,2,1⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_3 (s : Bool) :
    flight 4 (basis s) ⟨1,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_5 (s : Bool) :
    flight 4 (basis s) ⟨1,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_2_7 (s : Bool) :
    flight 4 (basis s) ⟨1,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨1,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨1,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_1 (s : Bool) :
    flight 4 (basis s) ⟨1,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_3 (s : Bool) :
    flight 4 (basis s) ⟨1,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_5 (s : Bool) :
    flight 4 (basis s) ⟨1,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_1_4_7 (s : Bool) :
    flight 4 (basis s) ⟨1,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨3,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨3,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨3,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨3,0,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_1 (s : Bool) :
    flight 4 (basis s) ⟨3,0,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_3 (s : Bool) :
    flight 4 (basis s) ⟨3,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_5 (s : Bool) :
    flight 4 (basis s) ⟨3,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_0_7 (s : Bool) :
    flight 4 (basis s) ⟨3,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨3,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨3,2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_1 (s : Bool) :
    flight 4 (basis s) ⟨3,2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_3 (s : Bool) :
    flight 4 (basis s) ⟨3,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_5 (s : Bool) :
    flight 4 (basis s) ⟨3,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_2_7 (s : Bool) :
    flight 4 (basis s) ⟨3,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨3,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨3,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_1 (s : Bool) :
    flight 4 (basis s) ⟨3,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_3 (s : Bool) :
    flight 4 (basis s) ⟨3,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_5 (s : Bool) :
    flight 4 (basis s) ⟨3,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_3_4_7 (s : Bool) :
    flight 4 (basis s) ⟨3,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_m3 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_m1 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_1 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_3 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_5 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m4_7 (s : Bool) :
    flight 4 (basis s) ⟨5,-4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_m3 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_m1 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_1 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_3 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_5 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_m2_7 (s : Bool) :
    flight 4 (basis s) ⟨5,-2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_m3 (s : Bool) :
    flight 4 (basis s) ⟨5,0,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_m1 (s : Bool) :
    flight 4 (basis s) ⟨5,0,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_1 (s : Bool) :
    flight 4 (basis s) ⟨5,0,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_3 (s : Bool) :
    flight 4 (basis s) ⟨5,0,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_5 (s : Bool) :
    flight 4 (basis s) ⟨5,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_0_7 (s : Bool) :
    flight 4 (basis s) ⟨5,0,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_m3 (s : Bool) :
    flight 4 (basis s) ⟨5,2,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_m1 (s : Bool) :
    flight 4 (basis s) ⟨5,2,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_1 (s : Bool) :
    flight 4 (basis s) ⟨5,2,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_3 (s : Bool) :
    flight 4 (basis s) ⟨5,2,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_5 (s : Bool) :
    flight 4 (basis s) ⟨5,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_2_7 (s : Bool) :
    flight 4 (basis s) ⟨5,2,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_m3 (s : Bool) :
    flight 4 (basis s) ⟨5,4,-3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_m1 (s : Bool) :
    flight 4 (basis s) ⟨5,4,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_1 (s : Bool) :
    flight 4 (basis s) ⟨5,4,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_3 (s : Bool) :
    flight 4 (basis s) ⟨5,4,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_5 (s : Bool) :
    flight 4 (basis s) ⟨5,4,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c4_5_4_7 (s : Bool) :
    flight 4 (basis s) ⟨5,4,7⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s <;> decide +kernel

private theorem c5_m5_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-5,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-4,-2⟩ ⟨-5,-4,-3⟩ ⟨-5,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_m3 false) (c4_m5_m4_m1 false)
  | true => exact explicitParents 4 true ⟨-5,-4,-2⟩ ⟨-5,-4,-3⟩ ⟨-5,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_m3 true) (c4_m5_m4_m1 true)

private theorem c5_m5_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨-5,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-4,0⟩ ⟨-5,-4,-1⟩ ⟨-5,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_m1 false) (c4_m5_m4_1 false)
  | true => exact explicitParents 4 true ⟨-5,-4,0⟩ ⟨-5,-4,-1⟩ ⟨-5,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_m1 true) (c4_m5_m4_1 true)

private theorem c5_m5_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨-5,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-4,2⟩ ⟨-5,-4,1⟩ ⟨-5,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_1 false) (c4_m5_m4_3 false)
  | true => exact explicitParents 4 true ⟨-5,-4,2⟩ ⟨-5,-4,1⟩ ⟨-5,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_1 true) (c4_m5_m4_3 true)

private theorem c5_m5_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨-5,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-4,4⟩ ⟨-5,-4,3⟩ ⟨-5,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_3 false) (c4_m5_m4_5 false)
  | true => exact explicitParents 4 true ⟨-5,-4,4⟩ ⟨-5,-4,3⟩ ⟨-5,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_3 true) (c4_m5_m4_5 true)

private theorem c5_m5_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨-5,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-4,6⟩ ⟨-5,-4,5⟩ ⟨-5,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_5 false) (c4_m5_m4_7 false)
  | true => exact explicitParents 4 true ⟨-5,-4,6⟩ ⟨-5,-4,5⟩ ⟨-5,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m4_5 true) (c4_m5_m4_7 true)

private theorem c5_m5_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-5,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-2,-2⟩ ⟨-5,-2,-3⟩ ⟨-5,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_m3 false) (c4_m5_m2_m1 false)
  | true => exact explicitParents 4 true ⟨-5,-2,-2⟩ ⟨-5,-2,-3⟩ ⟨-5,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_m3 true) (c4_m5_m2_m1 true)

private theorem c5_m5_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨-5,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-2,0⟩ ⟨-5,-2,-1⟩ ⟨-5,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_m1 false) (c4_m5_m2_1 false)
  | true => exact explicitParents 4 true ⟨-5,-2,0⟩ ⟨-5,-2,-1⟩ ⟨-5,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_m1 true) (c4_m5_m2_1 true)

private theorem c5_m5_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨-5,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-2,2⟩ ⟨-5,-2,1⟩ ⟨-5,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_1 false) (c4_m5_m2_3 false)
  | true => exact explicitParents 4 true ⟨-5,-2,2⟩ ⟨-5,-2,1⟩ ⟨-5,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_1 true) (c4_m5_m2_3 true)

private theorem c5_m5_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨-5,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-2,4⟩ ⟨-5,-2,3⟩ ⟨-5,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_3 false) (c4_m5_m2_5 false)
  | true => exact explicitParents 4 true ⟨-5,-2,4⟩ ⟨-5,-2,3⟩ ⟨-5,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_3 true) (c4_m5_m2_5 true)

private theorem c5_m5_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨-5,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,-2,6⟩ ⟨-5,-2,5⟩ ⟨-5,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_5 false) (c4_m5_m2_7 false)
  | true => exact explicitParents 4 true ⟨-5,-2,6⟩ ⟨-5,-2,5⟩ ⟨-5,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_m2_5 true) (c4_m5_m2_7 true)

private theorem c5_m5_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨-5,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,0,-2⟩ ⟨-5,0,-3⟩ ⟨-5,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_m3 false) (c4_m5_0_m1 false)
  | true => exact explicitParents 4 true ⟨-5,0,-2⟩ ⟨-5,0,-3⟩ ⟨-5,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_m3 true) (c4_m5_0_m1 true)

private theorem c5_m5_0_0 (s : Bool) :
    flight 5 (basis s) ⟨-5,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,0,0⟩ ⟨-5,0,-1⟩ ⟨-5,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_m1 false) (c4_m5_0_1 false)
  | true => exact explicitParents 4 true ⟨-5,0,0⟩ ⟨-5,0,-1⟩ ⟨-5,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_m1 true) (c4_m5_0_1 true)

private theorem c5_m5_0_2 (s : Bool) :
    flight 5 (basis s) ⟨-5,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,0,2⟩ ⟨-5,0,1⟩ ⟨-5,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_1 false) (c4_m5_0_3 false)
  | true => exact explicitParents 4 true ⟨-5,0,2⟩ ⟨-5,0,1⟩ ⟨-5,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_1 true) (c4_m5_0_3 true)

private theorem c5_m5_0_4 (s : Bool) :
    flight 5 (basis s) ⟨-5,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,0,4⟩ ⟨-5,0,3⟩ ⟨-5,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_3 false) (c4_m5_0_5 false)
  | true => exact explicitParents 4 true ⟨-5,0,4⟩ ⟨-5,0,3⟩ ⟨-5,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_3 true) (c4_m5_0_5 true)

private theorem c5_m5_0_6 (s : Bool) :
    flight 5 (basis s) ⟨-5,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,0,6⟩ ⟨-5,0,5⟩ ⟨-5,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_5 false) (c4_m5_0_7 false)
  | true => exact explicitParents 4 true ⟨-5,0,6⟩ ⟨-5,0,5⟩ ⟨-5,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_0_5 true) (c4_m5_0_7 true)

private theorem c5_m5_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-5,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,2,-2⟩ ⟨-5,2,-3⟩ ⟨-5,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_m3 false) (c4_m5_2_m1 false)
  | true => exact explicitParents 4 true ⟨-5,2,-2⟩ ⟨-5,2,-3⟩ ⟨-5,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_m3 true) (c4_m5_2_m1 true)

private theorem c5_m5_2_0 (s : Bool) :
    flight 5 (basis s) ⟨-5,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,2,0⟩ ⟨-5,2,-1⟩ ⟨-5,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_m1 false) (c4_m5_2_1 false)
  | true => exact explicitParents 4 true ⟨-5,2,0⟩ ⟨-5,2,-1⟩ ⟨-5,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_m1 true) (c4_m5_2_1 true)

private theorem c5_m5_2_2 (s : Bool) :
    flight 5 (basis s) ⟨-5,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,2,2⟩ ⟨-5,2,1⟩ ⟨-5,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_1 false) (c4_m5_2_3 false)
  | true => exact explicitParents 4 true ⟨-5,2,2⟩ ⟨-5,2,1⟩ ⟨-5,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_1 true) (c4_m5_2_3 true)

private theorem c5_m5_2_4 (s : Bool) :
    flight 5 (basis s) ⟨-5,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,2,4⟩ ⟨-5,2,3⟩ ⟨-5,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_3 false) (c4_m5_2_5 false)
  | true => exact explicitParents 4 true ⟨-5,2,4⟩ ⟨-5,2,3⟩ ⟨-5,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_3 true) (c4_m5_2_5 true)

private theorem c5_m5_2_6 (s : Bool) :
    flight 5 (basis s) ⟨-5,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,2,6⟩ ⟨-5,2,5⟩ ⟨-5,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_5 false) (c4_m5_2_7 false)
  | true => exact explicitParents 4 true ⟨-5,2,6⟩ ⟨-5,2,5⟩ ⟨-5,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_2_5 true) (c4_m5_2_7 true)

private theorem c5_m5_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-5,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,4,-2⟩ ⟨-5,4,-3⟩ ⟨-5,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_m3 false) (c4_m5_4_m1 false)
  | true => exact explicitParents 4 true ⟨-5,4,-2⟩ ⟨-5,4,-3⟩ ⟨-5,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_m3 true) (c4_m5_4_m1 true)

private theorem c5_m5_4_0 (s : Bool) :
    flight 5 (basis s) ⟨-5,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,4,0⟩ ⟨-5,4,-1⟩ ⟨-5,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_m1 false) (c4_m5_4_1 false)
  | true => exact explicitParents 4 true ⟨-5,4,0⟩ ⟨-5,4,-1⟩ ⟨-5,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_m1 true) (c4_m5_4_1 true)

private theorem c5_m5_4_2 (s : Bool) :
    flight 5 (basis s) ⟨-5,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,4,2⟩ ⟨-5,4,1⟩ ⟨-5,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_1 false) (c4_m5_4_3 false)
  | true => exact explicitParents 4 true ⟨-5,4,2⟩ ⟨-5,4,1⟩ ⟨-5,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_1 true) (c4_m5_4_3 true)

private theorem c5_m5_4_4 (s : Bool) :
    flight 5 (basis s) ⟨-5,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,4,4⟩ ⟨-5,4,3⟩ ⟨-5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_3 false) (c4_m5_4_5 false)
  | true => exact explicitParents 4 true ⟨-5,4,4⟩ ⟨-5,4,3⟩ ⟨-5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_3 true) (c4_m5_4_5 true)

private theorem c5_m5_4_6 (s : Bool) :
    flight 5 (basis s) ⟨-5,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-5,4,6⟩ ⟨-5,4,5⟩ ⟨-5,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_5 false) (c4_m5_4_7 false)
  | true => exact explicitParents 4 true ⟨-5,4,6⟩ ⟨-5,4,5⟩ ⟨-5,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m5_4_5 true) (c4_m5_4_7 true)

private theorem c5_m3_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-3,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-4,-2⟩ ⟨-3,-4,-3⟩ ⟨-3,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_m3 false) (c4_m3_m4_m1 false)
  | true => exact explicitParents 4 true ⟨-3,-4,-2⟩ ⟨-3,-4,-3⟩ ⟨-3,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_m3 true) (c4_m3_m4_m1 true)

private theorem c5_m3_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨-3,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-4,0⟩ ⟨-3,-4,-1⟩ ⟨-3,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_m1 false) (c4_m3_m4_1 false)
  | true => exact explicitParents 4 true ⟨-3,-4,0⟩ ⟨-3,-4,-1⟩ ⟨-3,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_m1 true) (c4_m3_m4_1 true)

private theorem c5_m3_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨-3,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-4,2⟩ ⟨-3,-4,1⟩ ⟨-3,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_1 false) (c4_m3_m4_3 false)
  | true => exact explicitParents 4 true ⟨-3,-4,2⟩ ⟨-3,-4,1⟩ ⟨-3,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_1 true) (c4_m3_m4_3 true)

private theorem c5_m3_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨-3,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-4,4⟩ ⟨-3,-4,3⟩ ⟨-3,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_3 false) (c4_m3_m4_5 false)
  | true => exact explicitParents 4 true ⟨-3,-4,4⟩ ⟨-3,-4,3⟩ ⟨-3,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_3 true) (c4_m3_m4_5 true)

private theorem c5_m3_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨-3,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-4,6⟩ ⟨-3,-4,5⟩ ⟨-3,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_5 false) (c4_m3_m4_7 false)
  | true => exact explicitParents 4 true ⟨-3,-4,6⟩ ⟨-3,-4,5⟩ ⟨-3,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m4_5 true) (c4_m3_m4_7 true)

private theorem c5_m3_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-3,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-2,-2⟩ ⟨-3,-2,-3⟩ ⟨-3,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_m3 false) (c4_m3_m2_m1 false)
  | true => exact explicitParents 4 true ⟨-3,-2,-2⟩ ⟨-3,-2,-3⟩ ⟨-3,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_m3 true) (c4_m3_m2_m1 true)

private theorem c5_m3_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨-3,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-2,0⟩ ⟨-3,-2,-1⟩ ⟨-3,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_m1 false) (c4_m3_m2_1 false)
  | true => exact explicitParents 4 true ⟨-3,-2,0⟩ ⟨-3,-2,-1⟩ ⟨-3,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_m1 true) (c4_m3_m2_1 true)

private theorem c5_m3_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨-3,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-2,2⟩ ⟨-3,-2,1⟩ ⟨-3,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_1 false) (c4_m3_m2_3 false)
  | true => exact explicitParents 4 true ⟨-3,-2,2⟩ ⟨-3,-2,1⟩ ⟨-3,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_1 true) (c4_m3_m2_3 true)

private theorem c5_m3_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨-3,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-2,4⟩ ⟨-3,-2,3⟩ ⟨-3,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_3 false) (c4_m3_m2_5 false)
  | true => exact explicitParents 4 true ⟨-3,-2,4⟩ ⟨-3,-2,3⟩ ⟨-3,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_3 true) (c4_m3_m2_5 true)

private theorem c5_m3_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨-3,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,-2,6⟩ ⟨-3,-2,5⟩ ⟨-3,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_5 false) (c4_m3_m2_7 false)
  | true => exact explicitParents 4 true ⟨-3,-2,6⟩ ⟨-3,-2,5⟩ ⟨-3,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_m2_5 true) (c4_m3_m2_7 true)

private theorem c5_m3_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨-3,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,0,-2⟩ ⟨-3,0,-3⟩ ⟨-3,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_m3 false) (c4_m3_0_m1 false)
  | true => exact explicitParents 4 true ⟨-3,0,-2⟩ ⟨-3,0,-3⟩ ⟨-3,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_m3 true) (c4_m3_0_m1 true)

private theorem c5_m3_0_0 (s : Bool) :
    flight 5 (basis s) ⟨-3,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,0,0⟩ ⟨-3,0,-1⟩ ⟨-3,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_m1 false) (c4_m3_0_1 false)
  | true => exact explicitParents 4 true ⟨-3,0,0⟩ ⟨-3,0,-1⟩ ⟨-3,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_m1 true) (c4_m3_0_1 true)

private theorem c5_m3_0_2 (s : Bool) :
    flight 5 (basis s) ⟨-3,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,0,2⟩ ⟨-3,0,1⟩ ⟨-3,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_1 false) (c4_m3_0_3 false)
  | true => exact explicitParents 4 true ⟨-3,0,2⟩ ⟨-3,0,1⟩ ⟨-3,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_1 true) (c4_m3_0_3 true)

private theorem c5_m3_0_4 (s : Bool) :
    flight 5 (basis s) ⟨-3,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,0,4⟩ ⟨-3,0,3⟩ ⟨-3,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_3 false) (c4_m3_0_5 false)
  | true => exact explicitParents 4 true ⟨-3,0,4⟩ ⟨-3,0,3⟩ ⟨-3,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_3 true) (c4_m3_0_5 true)

private theorem c5_m3_0_6 (s : Bool) :
    flight 5 (basis s) ⟨-3,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,0,6⟩ ⟨-3,0,5⟩ ⟨-3,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_5 false) (c4_m3_0_7 false)
  | true => exact explicitParents 4 true ⟨-3,0,6⟩ ⟨-3,0,5⟩ ⟨-3,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_0_5 true) (c4_m3_0_7 true)

private theorem c5_m3_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-3,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,2,-2⟩ ⟨-3,2,-3⟩ ⟨-3,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_m3 false) (c4_m3_2_m1 false)
  | true => exact explicitParents 4 true ⟨-3,2,-2⟩ ⟨-3,2,-3⟩ ⟨-3,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_m3 true) (c4_m3_2_m1 true)

private theorem c5_m3_2_0 (s : Bool) :
    flight 5 (basis s) ⟨-3,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,2,0⟩ ⟨-3,2,-1⟩ ⟨-3,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_m1 false) (c4_m3_2_1 false)
  | true => exact explicitParents 4 true ⟨-3,2,0⟩ ⟨-3,2,-1⟩ ⟨-3,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_m1 true) (c4_m3_2_1 true)

private theorem c5_m3_2_2 (s : Bool) :
    flight 5 (basis s) ⟨-3,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,2,2⟩ ⟨-3,2,1⟩ ⟨-3,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_1 false) (c4_m3_2_3 false)
  | true => exact explicitParents 4 true ⟨-3,2,2⟩ ⟨-3,2,1⟩ ⟨-3,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_1 true) (c4_m3_2_3 true)

private theorem c5_m3_2_4 (s : Bool) :
    flight 5 (basis s) ⟨-3,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,2,4⟩ ⟨-3,2,3⟩ ⟨-3,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_3 false) (c4_m3_2_5 false)
  | true => exact explicitParents 4 true ⟨-3,2,4⟩ ⟨-3,2,3⟩ ⟨-3,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_3 true) (c4_m3_2_5 true)

private theorem c5_m3_2_6 (s : Bool) :
    flight 5 (basis s) ⟨-3,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,2,6⟩ ⟨-3,2,5⟩ ⟨-3,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_5 false) (c4_m3_2_7 false)
  | true => exact explicitParents 4 true ⟨-3,2,6⟩ ⟨-3,2,5⟩ ⟨-3,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_2_5 true) (c4_m3_2_7 true)

private theorem c5_m3_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-3,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,4,-2⟩ ⟨-3,4,-3⟩ ⟨-3,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_m3 false) (c4_m3_4_m1 false)
  | true => exact explicitParents 4 true ⟨-3,4,-2⟩ ⟨-3,4,-3⟩ ⟨-3,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_m3 true) (c4_m3_4_m1 true)

private theorem c5_m3_4_0 (s : Bool) :
    flight 5 (basis s) ⟨-3,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,4,0⟩ ⟨-3,4,-1⟩ ⟨-3,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_m1 false) (c4_m3_4_1 false)
  | true => exact explicitParents 4 true ⟨-3,4,0⟩ ⟨-3,4,-1⟩ ⟨-3,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_m1 true) (c4_m3_4_1 true)

private theorem c5_m3_4_2 (s : Bool) :
    flight 5 (basis s) ⟨-3,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,4,2⟩ ⟨-3,4,1⟩ ⟨-3,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_1 false) (c4_m3_4_3 false)
  | true => exact explicitParents 4 true ⟨-3,4,2⟩ ⟨-3,4,1⟩ ⟨-3,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_1 true) (c4_m3_4_3 true)

private theorem c5_m3_4_4 (s : Bool) :
    flight 5 (basis s) ⟨-3,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,4,4⟩ ⟨-3,4,3⟩ ⟨-3,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_3 false) (c4_m3_4_5 false)
  | true => exact explicitParents 4 true ⟨-3,4,4⟩ ⟨-3,4,3⟩ ⟨-3,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_3 true) (c4_m3_4_5 true)

private theorem c5_m3_4_6 (s : Bool) :
    flight 5 (basis s) ⟨-3,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-3,4,6⟩ ⟨-3,4,5⟩ ⟨-3,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_5 false) (c4_m3_4_7 false)
  | true => exact explicitParents 4 true ⟨-3,4,6⟩ ⟨-3,4,5⟩ ⟨-3,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m3_4_5 true) (c4_m3_4_7 true)

private theorem c5_m1_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-1,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-4,-2⟩ ⟨-1,-4,-3⟩ ⟨-1,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_m3 false) (c4_m1_m4_m1 false)
  | true => exact explicitParents 4 true ⟨-1,-4,-2⟩ ⟨-1,-4,-3⟩ ⟨-1,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_m3 true) (c4_m1_m4_m1 true)

private theorem c5_m1_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨-1,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-4,0⟩ ⟨-1,-4,-1⟩ ⟨-1,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_m1 false) (c4_m1_m4_1 false)
  | true => exact explicitParents 4 true ⟨-1,-4,0⟩ ⟨-1,-4,-1⟩ ⟨-1,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_m1 true) (c4_m1_m4_1 true)

private theorem c5_m1_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨-1,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-4,2⟩ ⟨-1,-4,1⟩ ⟨-1,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_1 false) (c4_m1_m4_3 false)
  | true => exact explicitParents 4 true ⟨-1,-4,2⟩ ⟨-1,-4,1⟩ ⟨-1,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_1 true) (c4_m1_m4_3 true)

private theorem c5_m1_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨-1,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-4,4⟩ ⟨-1,-4,3⟩ ⟨-1,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_3 false) (c4_m1_m4_5 false)
  | true => exact explicitParents 4 true ⟨-1,-4,4⟩ ⟨-1,-4,3⟩ ⟨-1,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_3 true) (c4_m1_m4_5 true)

private theorem c5_m1_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨-1,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-4,6⟩ ⟨-1,-4,5⟩ ⟨-1,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_5 false) (c4_m1_m4_7 false)
  | true => exact explicitParents 4 true ⟨-1,-4,6⟩ ⟨-1,-4,5⟩ ⟨-1,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m4_5 true) (c4_m1_m4_7 true)

private theorem c5_m1_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-1,-2,-2⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩ rfl rfl (c4_m1_m2_m3 false) (c4_m1_m2_m1 false)
  | true => exact explicitParents 4 true ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩ rfl rfl (c4_m1_m2_m3 true) (c4_m1_m2_m1 true)

private theorem c5_m1_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨-1,-2,0⟩ = (if s then ⟨-1,0,0,-1⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩ ⟨0,0,1,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c4_m1_m2_m1 false) (c4_m1_m2_1 false)
  | true => exact explicitParents 4 true ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩ rfl rfl (c4_m1_m2_m1 true) (c4_m1_m2_1 true)

private theorem c5_m1_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨-1,-2,2⟩ = (if s then ⟨0,1,0,0⟩ else ⟨1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-2,2⟩ ⟨-1,-2,1⟩ ⟨-1,-2,3⟩ ⟨0,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_1 false) (c4_m1_m2_3 false)
  | true => exact explicitParents 4 true ⟨-1,-2,2⟩ ⟨-1,-2,1⟩ ⟨-1,-2,3⟩ ⟨0,0,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_1 true) (c4_m1_m2_3 true)

private theorem c5_m1_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨-1,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-2,4⟩ ⟨-1,-2,3⟩ ⟨-1,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_3 false) (c4_m1_m2_5 false)
  | true => exact explicitParents 4 true ⟨-1,-2,4⟩ ⟨-1,-2,3⟩ ⟨-1,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_3 true) (c4_m1_m2_5 true)

private theorem c5_m1_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨-1,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,-2,6⟩ ⟨-1,-2,5⟩ ⟨-1,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_5 false) (c4_m1_m2_7 false)
  | true => exact explicitParents 4 true ⟨-1,-2,6⟩ ⟨-1,-2,5⟩ ⟨-1,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_m2_5 true) (c4_m1_m2_7 true)

private theorem c5_m1_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨-1,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,0,-2⟩ ⟨-1,0,-3⟩ ⟨-1,0,-1⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,-1⟩ rfl rfl (c4_m1_0_m3 false) (c4_m1_0_m1 false)
  | true => exact explicitParents 4 true ⟨-1,0,-2⟩ ⟨-1,0,-3⟩ ⟨-1,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,-1,-1,0⟩ rfl rfl (c4_m1_0_m3 true) (c4_m1_0_m1 true)

private theorem c5_m1_0_0 (s : Bool) :
    flight 5 (basis s) ⟨-1,0,0⟩ = (if s then ⟨0,-2,-2,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩ ⟨-1,0,0,-1⟩ ⟨0,1,1,0⟩ rfl rfl (c4_m1_0_m1 false) (c4_m1_0_1 false)
  | true => exact explicitParents 4 true ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩ ⟨0,-1,-1,0⟩ ⟨-1,0,0,-1⟩ rfl rfl (c4_m1_0_m1 true) (c4_m1_0_1 true)

private theorem c5_m1_0_2 (s : Bool) :
    flight 5 (basis s) ⟨-1,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_1 false) (c4_m1_0_3 false)
  | true => exact explicitParents 4 true ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨-1,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_1 true) (c4_m1_0_3 true)

private theorem c5_m1_0_4 (s : Bool) :
    flight 5 (basis s) ⟨-1,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,0,4⟩ ⟨-1,0,3⟩ ⟨-1,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_3 false) (c4_m1_0_5 false)
  | true => exact explicitParents 4 true ⟨-1,0,4⟩ ⟨-1,0,3⟩ ⟨-1,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_3 true) (c4_m1_0_5 true)

private theorem c5_m1_0_6 (s : Bool) :
    flight 5 (basis s) ⟨-1,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,0,6⟩ ⟨-1,0,5⟩ ⟨-1,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_5 false) (c4_m1_0_7 false)
  | true => exact explicitParents 4 true ⟨-1,0,6⟩ ⟨-1,0,5⟩ ⟨-1,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_0_5 true) (c4_m1_0_7 true)

private theorem c5_m1_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨-1,2,-2⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,2,-2⟩ ⟨-1,2,-3⟩ ⟨-1,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c4_m1_2_m3 false) (c4_m1_2_m1 false)
  | true => exact explicitParents 4 true ⟨-1,2,-2⟩ ⟨-1,2,-3⟩ ⟨-1,2,-1⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c4_m1_2_m3 true) (c4_m1_2_m1 true)

private theorem c5_m1_2_0 (s : Bool) :
    flight 5 (basis s) ⟨-1,2,0⟩ = (if s then ⟨1,0,0,1⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩ ⟨0,1,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c4_m1_2_m1 false) (c4_m1_2_1 false)
  | true => exact explicitParents 4 true ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩ ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c4_m1_2_m1 true) (c4_m1_2_1 true)

private theorem c5_m1_2_2 (s : Bool) :
    flight 5 (basis s) ⟨-1,2,2⟩ = (if s then ⟨0,1,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,2,2⟩ ⟨-1,2,1⟩ ⟨-1,2,3⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_1 false) (c4_m1_2_3 false)
  | true => exact explicitParents 4 true ⟨-1,2,2⟩ ⟨-1,2,1⟩ ⟨-1,2,3⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_1 true) (c4_m1_2_3 true)

private theorem c5_m1_2_4 (s : Bool) :
    flight 5 (basis s) ⟨-1,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,2,4⟩ ⟨-1,2,3⟩ ⟨-1,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_3 false) (c4_m1_2_5 false)
  | true => exact explicitParents 4 true ⟨-1,2,4⟩ ⟨-1,2,3⟩ ⟨-1,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_3 true) (c4_m1_2_5 true)

private theorem c5_m1_2_6 (s : Bool) :
    flight 5 (basis s) ⟨-1,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,2,6⟩ ⟨-1,2,5⟩ ⟨-1,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_5 false) (c4_m1_2_7 false)
  | true => exact explicitParents 4 true ⟨-1,2,6⟩ ⟨-1,2,5⟩ ⟨-1,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_2_5 true) (c4_m1_2_7 true)

private theorem c5_m1_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨-1,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,4,-2⟩ ⟨-1,4,-3⟩ ⟨-1,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_m3 false) (c4_m1_4_m1 false)
  | true => exact explicitParents 4 true ⟨-1,4,-2⟩ ⟨-1,4,-3⟩ ⟨-1,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_m3 true) (c4_m1_4_m1 true)

private theorem c5_m1_4_0 (s : Bool) :
    flight 5 (basis s) ⟨-1,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,4,0⟩ ⟨-1,4,-1⟩ ⟨-1,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_m1 false) (c4_m1_4_1 false)
  | true => exact explicitParents 4 true ⟨-1,4,0⟩ ⟨-1,4,-1⟩ ⟨-1,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_m1 true) (c4_m1_4_1 true)

private theorem c5_m1_4_2 (s : Bool) :
    flight 5 (basis s) ⟨-1,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,4,2⟩ ⟨-1,4,1⟩ ⟨-1,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_1 false) (c4_m1_4_3 false)
  | true => exact explicitParents 4 true ⟨-1,4,2⟩ ⟨-1,4,1⟩ ⟨-1,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_1 true) (c4_m1_4_3 true)

private theorem c5_m1_4_4 (s : Bool) :
    flight 5 (basis s) ⟨-1,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,4,4⟩ ⟨-1,4,3⟩ ⟨-1,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_3 false) (c4_m1_4_5 false)
  | true => exact explicitParents 4 true ⟨-1,4,4⟩ ⟨-1,4,3⟩ ⟨-1,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_3 true) (c4_m1_4_5 true)

private theorem c5_m1_4_6 (s : Bool) :
    flight 5 (basis s) ⟨-1,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨-1,4,6⟩ ⟨-1,4,5⟩ ⟨-1,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_5 false) (c4_m1_4_7 false)
  | true => exact explicitParents 4 true ⟨-1,4,6⟩ ⟨-1,4,5⟩ ⟨-1,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_m1_4_5 true) (c4_m1_4_7 true)

private theorem c5_1_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨1,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-4,-2⟩ ⟨1,-4,-3⟩ ⟨1,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_m3 false) (c4_1_m4_m1 false)
  | true => exact explicitParents 4 true ⟨1,-4,-2⟩ ⟨1,-4,-3⟩ ⟨1,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_m3 true) (c4_1_m4_m1 true)

private theorem c5_1_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨1,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-4,0⟩ ⟨1,-4,-1⟩ ⟨1,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_m1 false) (c4_1_m4_1 false)
  | true => exact explicitParents 4 true ⟨1,-4,0⟩ ⟨1,-4,-1⟩ ⟨1,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_m1 true) (c4_1_m4_1 true)

private theorem c5_1_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨1,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-4,2⟩ ⟨1,-4,1⟩ ⟨1,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_1 false) (c4_1_m4_3 false)
  | true => exact explicitParents 4 true ⟨1,-4,2⟩ ⟨1,-4,1⟩ ⟨1,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_1 true) (c4_1_m4_3 true)

private theorem c5_1_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨1,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-4,4⟩ ⟨1,-4,3⟩ ⟨1,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_3 false) (c4_1_m4_5 false)
  | true => exact explicitParents 4 true ⟨1,-4,4⟩ ⟨1,-4,3⟩ ⟨1,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_3 true) (c4_1_m4_5 true)

private theorem c5_1_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨1,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-4,6⟩ ⟨1,-4,5⟩ ⟨1,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_5 false) (c4_1_m4_7 false)
  | true => exact explicitParents 4 true ⟨1,-4,6⟩ ⟨1,-4,5⟩ ⟨1,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m4_5 true) (c4_1_m4_7 true)

private theorem c5_1_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨1,-2,-2⟩ = (if s then ⟨0,0,0,-1⟩ else ⟨0,0,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c4_1_m2_m3 false) (c4_1_m2_m1 false)
  | true => exact explicitParents 4 true ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩ rfl rfl (c4_1_m2_m3 true) (c4_1_m2_m1 true)

private theorem c5_1_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨1,-2,0⟩ = (if s then ⟨0,1,1,0⟩ else ⟨1,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩ ⟨0,0,0,-1⟩ ⟨0,0,1,0⟩ rfl rfl (c4_1_m2_m1 false) (c4_1_m2_1 false)
  | true => exact explicitParents 4 true ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩ rfl rfl (c4_1_m2_m1 true) (c4_1_m2_1 true)

private theorem c5_1_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨1,-2,2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-2,2⟩ ⟨1,-2,1⟩ ⟨1,-2,3⟩ ⟨0,0,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_1 false) (c4_1_m2_3 false)
  | true => exact explicitParents 4 true ⟨1,-2,2⟩ ⟨1,-2,1⟩ ⟨1,-2,3⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_1 true) (c4_1_m2_3 true)

private theorem c5_1_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨1,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-2,4⟩ ⟨1,-2,3⟩ ⟨1,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_3 false) (c4_1_m2_5 false)
  | true => exact explicitParents 4 true ⟨1,-2,4⟩ ⟨1,-2,3⟩ ⟨1,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_3 true) (c4_1_m2_5 true)

private theorem c5_1_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨1,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,-2,6⟩ ⟨1,-2,5⟩ ⟨1,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_5 false) (c4_1_m2_7 false)
  | true => exact explicitParents 4 true ⟨1,-2,6⟩ ⟨1,-2,5⟩ ⟨1,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_m2_5 true) (c4_1_m2_7 true)

private theorem c5_1_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨1,0,-2⟩ = (if s then ⟨0,0,2,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,0,-2⟩ ⟨1,0,-3⟩ ⟨1,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,-1,-1,0⟩ rfl rfl (c4_1_0_m3 false) (c4_1_0_m1 false)
  | true => exact explicitParents 4 true ⟨1,0,-2⟩ ⟨1,0,-3⟩ ⟨1,0,-1⟩ ⟨0,0,0,0⟩ ⟨1,0,0,1⟩ rfl rfl (c4_1_0_m3 true) (c4_1_0_m1 true)

private theorem c5_1_0_0 (s : Bool) :
    flight 5 (basis s) ⟨1,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,-2,2,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩ ⟨0,-1,-1,0⟩ ⟨1,0,0,1⟩ rfl rfl (c4_1_0_m1 false) (c4_1_0_1 false)
  | true => exact explicitParents 4 true ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩ ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ rfl rfl (c4_1_0_m1 true) (c4_1_0_1 true)

private theorem c5_1_0_2 (s : Bool) :
    flight 5 (basis s) ⟨1,0,2⟩ = (if s then ⟨0,2,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_1 false) (c4_1_0_3 false)
  | true => exact explicitParents 4 true ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_1 true) (c4_1_0_3 true)

private theorem c5_1_0_4 (s : Bool) :
    flight 5 (basis s) ⟨1,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,0,4⟩ ⟨1,0,3⟩ ⟨1,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_3 false) (c4_1_0_5 false)
  | true => exact explicitParents 4 true ⟨1,0,4⟩ ⟨1,0,3⟩ ⟨1,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_3 true) (c4_1_0_5 true)

private theorem c5_1_0_6 (s : Bool) :
    flight 5 (basis s) ⟨1,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,0,6⟩ ⟨1,0,5⟩ ⟨1,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_5 false) (c4_1_0_7 false)
  | true => exact explicitParents 4 true ⟨1,0,6⟩ ⟨1,0,5⟩ ⟨1,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_0_5 true) (c4_1_0_7 true)

private theorem c5_1_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨1,2,-2⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,2,-2⟩ ⟨1,2,-3⟩ ⟨1,2,-1⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c4_1_2_m3 false) (c4_1_2_m1 false)
  | true => exact explicitParents 4 true ⟨1,2,-2⟩ ⟨1,2,-3⟩ ⟨1,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c4_1_2_m3 true) (c4_1_2_m1 true)

private theorem c5_1_2_0 (s : Bool) :
    flight 5 (basis s) ⟨1,2,0⟩ = (if s then ⟨0,1,1,0⟩ else ⟨-1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩ ⟨-1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c4_1_2_m1 false) (c4_1_2_1 false)
  | true => exact explicitParents 4 true ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩ ⟨0,1,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c4_1_2_m1 true) (c4_1_2_1 true)

private theorem c5_1_2_2 (s : Bool) :
    flight 5 (basis s) ⟨1,2,2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,2,2⟩ ⟨1,2,1⟩ ⟨1,2,3⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_1 false) (c4_1_2_3 false)
  | true => exact explicitParents 4 true ⟨1,2,2⟩ ⟨1,2,1⟩ ⟨1,2,3⟩ ⟨1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_1 true) (c4_1_2_3 true)

private theorem c5_1_2_4 (s : Bool) :
    flight 5 (basis s) ⟨1,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,2,4⟩ ⟨1,2,3⟩ ⟨1,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_3 false) (c4_1_2_5 false)
  | true => exact explicitParents 4 true ⟨1,2,4⟩ ⟨1,2,3⟩ ⟨1,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_3 true) (c4_1_2_5 true)

private theorem c5_1_2_6 (s : Bool) :
    flight 5 (basis s) ⟨1,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,2,6⟩ ⟨1,2,5⟩ ⟨1,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_5 false) (c4_1_2_7 false)
  | true => exact explicitParents 4 true ⟨1,2,6⟩ ⟨1,2,5⟩ ⟨1,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_2_5 true) (c4_1_2_7 true)

private theorem c5_1_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨1,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,4,-2⟩ ⟨1,4,-3⟩ ⟨1,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_m3 false) (c4_1_4_m1 false)
  | true => exact explicitParents 4 true ⟨1,4,-2⟩ ⟨1,4,-3⟩ ⟨1,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_m3 true) (c4_1_4_m1 true)

private theorem c5_1_4_0 (s : Bool) :
    flight 5 (basis s) ⟨1,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,4,0⟩ ⟨1,4,-1⟩ ⟨1,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_m1 false) (c4_1_4_1 false)
  | true => exact explicitParents 4 true ⟨1,4,0⟩ ⟨1,4,-1⟩ ⟨1,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_m1 true) (c4_1_4_1 true)

private theorem c5_1_4_2 (s : Bool) :
    flight 5 (basis s) ⟨1,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,4,2⟩ ⟨1,4,1⟩ ⟨1,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_1 false) (c4_1_4_3 false)
  | true => exact explicitParents 4 true ⟨1,4,2⟩ ⟨1,4,1⟩ ⟨1,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_1 true) (c4_1_4_3 true)

private theorem c5_1_4_4 (s : Bool) :
    flight 5 (basis s) ⟨1,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,4,4⟩ ⟨1,4,3⟩ ⟨1,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_3 false) (c4_1_4_5 false)
  | true => exact explicitParents 4 true ⟨1,4,4⟩ ⟨1,4,3⟩ ⟨1,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_3 true) (c4_1_4_5 true)

private theorem c5_1_4_6 (s : Bool) :
    flight 5 (basis s) ⟨1,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨1,4,6⟩ ⟨1,4,5⟩ ⟨1,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_5 false) (c4_1_4_7 false)
  | true => exact explicitParents 4 true ⟨1,4,6⟩ ⟨1,4,5⟩ ⟨1,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_1_4_5 true) (c4_1_4_7 true)

private theorem c5_3_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨3,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-4,-2⟩ ⟨3,-4,-3⟩ ⟨3,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_m3 false) (c4_3_m4_m1 false)
  | true => exact explicitParents 4 true ⟨3,-4,-2⟩ ⟨3,-4,-3⟩ ⟨3,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_m3 true) (c4_3_m4_m1 true)

private theorem c5_3_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨3,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-4,0⟩ ⟨3,-4,-1⟩ ⟨3,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_m1 false) (c4_3_m4_1 false)
  | true => exact explicitParents 4 true ⟨3,-4,0⟩ ⟨3,-4,-1⟩ ⟨3,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_m1 true) (c4_3_m4_1 true)

private theorem c5_3_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨3,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-4,2⟩ ⟨3,-4,1⟩ ⟨3,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_1 false) (c4_3_m4_3 false)
  | true => exact explicitParents 4 true ⟨3,-4,2⟩ ⟨3,-4,1⟩ ⟨3,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_1 true) (c4_3_m4_3 true)

private theorem c5_3_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨3,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-4,4⟩ ⟨3,-4,3⟩ ⟨3,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_3 false) (c4_3_m4_5 false)
  | true => exact explicitParents 4 true ⟨3,-4,4⟩ ⟨3,-4,3⟩ ⟨3,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_3 true) (c4_3_m4_5 true)

private theorem c5_3_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨3,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-4,6⟩ ⟨3,-4,5⟩ ⟨3,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_5 false) (c4_3_m4_7 false)
  | true => exact explicitParents 4 true ⟨3,-4,6⟩ ⟨3,-4,5⟩ ⟨3,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m4_5 true) (c4_3_m4_7 true)

private theorem c5_3_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨3,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-2,-2⟩ ⟨3,-2,-3⟩ ⟨3,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_m3 false) (c4_3_m2_m1 false)
  | true => exact explicitParents 4 true ⟨3,-2,-2⟩ ⟨3,-2,-3⟩ ⟨3,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_m3 true) (c4_3_m2_m1 true)

private theorem c5_3_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨3,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-2,0⟩ ⟨3,-2,-1⟩ ⟨3,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_m1 false) (c4_3_m2_1 false)
  | true => exact explicitParents 4 true ⟨3,-2,0⟩ ⟨3,-2,-1⟩ ⟨3,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_m1 true) (c4_3_m2_1 true)

private theorem c5_3_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨3,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-2,2⟩ ⟨3,-2,1⟩ ⟨3,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_1 false) (c4_3_m2_3 false)
  | true => exact explicitParents 4 true ⟨3,-2,2⟩ ⟨3,-2,1⟩ ⟨3,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_1 true) (c4_3_m2_3 true)

private theorem c5_3_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨3,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-2,4⟩ ⟨3,-2,3⟩ ⟨3,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_3 false) (c4_3_m2_5 false)
  | true => exact explicitParents 4 true ⟨3,-2,4⟩ ⟨3,-2,3⟩ ⟨3,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_3 true) (c4_3_m2_5 true)

private theorem c5_3_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨3,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,-2,6⟩ ⟨3,-2,5⟩ ⟨3,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_5 false) (c4_3_m2_7 false)
  | true => exact explicitParents 4 true ⟨3,-2,6⟩ ⟨3,-2,5⟩ ⟨3,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_m2_5 true) (c4_3_m2_7 true)

private theorem c5_3_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨3,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,0,-2⟩ ⟨3,0,-3⟩ ⟨3,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_m3 false) (c4_3_0_m1 false)
  | true => exact explicitParents 4 true ⟨3,0,-2⟩ ⟨3,0,-3⟩ ⟨3,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_m3 true) (c4_3_0_m1 true)

private theorem c5_3_0_0 (s : Bool) :
    flight 5 (basis s) ⟨3,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,0,0⟩ ⟨3,0,-1⟩ ⟨3,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_m1 false) (c4_3_0_1 false)
  | true => exact explicitParents 4 true ⟨3,0,0⟩ ⟨3,0,-1⟩ ⟨3,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_m1 true) (c4_3_0_1 true)

private theorem c5_3_0_2 (s : Bool) :
    flight 5 (basis s) ⟨3,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,0,2⟩ ⟨3,0,1⟩ ⟨3,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_1 false) (c4_3_0_3 false)
  | true => exact explicitParents 4 true ⟨3,0,2⟩ ⟨3,0,1⟩ ⟨3,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_1 true) (c4_3_0_3 true)

private theorem c5_3_0_4 (s : Bool) :
    flight 5 (basis s) ⟨3,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,0,4⟩ ⟨3,0,3⟩ ⟨3,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_3 false) (c4_3_0_5 false)
  | true => exact explicitParents 4 true ⟨3,0,4⟩ ⟨3,0,3⟩ ⟨3,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_3 true) (c4_3_0_5 true)

private theorem c5_3_0_6 (s : Bool) :
    flight 5 (basis s) ⟨3,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,0,6⟩ ⟨3,0,5⟩ ⟨3,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_5 false) (c4_3_0_7 false)
  | true => exact explicitParents 4 true ⟨3,0,6⟩ ⟨3,0,5⟩ ⟨3,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_0_5 true) (c4_3_0_7 true)

private theorem c5_3_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨3,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,2,-2⟩ ⟨3,2,-3⟩ ⟨3,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_m3 false) (c4_3_2_m1 false)
  | true => exact explicitParents 4 true ⟨3,2,-2⟩ ⟨3,2,-3⟩ ⟨3,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_m3 true) (c4_3_2_m1 true)

private theorem c5_3_2_0 (s : Bool) :
    flight 5 (basis s) ⟨3,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,2,0⟩ ⟨3,2,-1⟩ ⟨3,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_m1 false) (c4_3_2_1 false)
  | true => exact explicitParents 4 true ⟨3,2,0⟩ ⟨3,2,-1⟩ ⟨3,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_m1 true) (c4_3_2_1 true)

private theorem c5_3_2_2 (s : Bool) :
    flight 5 (basis s) ⟨3,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,2,2⟩ ⟨3,2,1⟩ ⟨3,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_1 false) (c4_3_2_3 false)
  | true => exact explicitParents 4 true ⟨3,2,2⟩ ⟨3,2,1⟩ ⟨3,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_1 true) (c4_3_2_3 true)

private theorem c5_3_2_4 (s : Bool) :
    flight 5 (basis s) ⟨3,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,2,4⟩ ⟨3,2,3⟩ ⟨3,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_3 false) (c4_3_2_5 false)
  | true => exact explicitParents 4 true ⟨3,2,4⟩ ⟨3,2,3⟩ ⟨3,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_3 true) (c4_3_2_5 true)

private theorem c5_3_2_6 (s : Bool) :
    flight 5 (basis s) ⟨3,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,2,6⟩ ⟨3,2,5⟩ ⟨3,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_5 false) (c4_3_2_7 false)
  | true => exact explicitParents 4 true ⟨3,2,6⟩ ⟨3,2,5⟩ ⟨3,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_2_5 true) (c4_3_2_7 true)

private theorem c5_3_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨3,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,4,-2⟩ ⟨3,4,-3⟩ ⟨3,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_m3 false) (c4_3_4_m1 false)
  | true => exact explicitParents 4 true ⟨3,4,-2⟩ ⟨3,4,-3⟩ ⟨3,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_m3 true) (c4_3_4_m1 true)

private theorem c5_3_4_0 (s : Bool) :
    flight 5 (basis s) ⟨3,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,4,0⟩ ⟨3,4,-1⟩ ⟨3,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_m1 false) (c4_3_4_1 false)
  | true => exact explicitParents 4 true ⟨3,4,0⟩ ⟨3,4,-1⟩ ⟨3,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_m1 true) (c4_3_4_1 true)

private theorem c5_3_4_2 (s : Bool) :
    flight 5 (basis s) ⟨3,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,4,2⟩ ⟨3,4,1⟩ ⟨3,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_1 false) (c4_3_4_3 false)
  | true => exact explicitParents 4 true ⟨3,4,2⟩ ⟨3,4,1⟩ ⟨3,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_1 true) (c4_3_4_3 true)

private theorem c5_3_4_4 (s : Bool) :
    flight 5 (basis s) ⟨3,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,4,4⟩ ⟨3,4,3⟩ ⟨3,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_3 false) (c4_3_4_5 false)
  | true => exact explicitParents 4 true ⟨3,4,4⟩ ⟨3,4,3⟩ ⟨3,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_3 true) (c4_3_4_5 true)

private theorem c5_3_4_6 (s : Bool) :
    flight 5 (basis s) ⟨3,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨3,4,6⟩ ⟨3,4,5⟩ ⟨3,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_5 false) (c4_3_4_7 false)
  | true => exact explicitParents 4 true ⟨3,4,6⟩ ⟨3,4,5⟩ ⟨3,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_3_4_5 true) (c4_3_4_7 true)

private theorem c5_5_m4_m2 (s : Bool) :
    flight 5 (basis s) ⟨5,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-4,-2⟩ ⟨5,-4,-3⟩ ⟨5,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_m3 false) (c4_5_m4_m1 false)
  | true => exact explicitParents 4 true ⟨5,-4,-2⟩ ⟨5,-4,-3⟩ ⟨5,-4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_m3 true) (c4_5_m4_m1 true)

private theorem c5_5_m4_0 (s : Bool) :
    flight 5 (basis s) ⟨5,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-4,0⟩ ⟨5,-4,-1⟩ ⟨5,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_m1 false) (c4_5_m4_1 false)
  | true => exact explicitParents 4 true ⟨5,-4,0⟩ ⟨5,-4,-1⟩ ⟨5,-4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_m1 true) (c4_5_m4_1 true)

private theorem c5_5_m4_2 (s : Bool) :
    flight 5 (basis s) ⟨5,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-4,2⟩ ⟨5,-4,1⟩ ⟨5,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_1 false) (c4_5_m4_3 false)
  | true => exact explicitParents 4 true ⟨5,-4,2⟩ ⟨5,-4,1⟩ ⟨5,-4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_1 true) (c4_5_m4_3 true)

private theorem c5_5_m4_4 (s : Bool) :
    flight 5 (basis s) ⟨5,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-4,4⟩ ⟨5,-4,3⟩ ⟨5,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_3 false) (c4_5_m4_5 false)
  | true => exact explicitParents 4 true ⟨5,-4,4⟩ ⟨5,-4,3⟩ ⟨5,-4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_3 true) (c4_5_m4_5 true)

private theorem c5_5_m4_6 (s : Bool) :
    flight 5 (basis s) ⟨5,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-4,6⟩ ⟨5,-4,5⟩ ⟨5,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_5 false) (c4_5_m4_7 false)
  | true => exact explicitParents 4 true ⟨5,-4,6⟩ ⟨5,-4,5⟩ ⟨5,-4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m4_5 true) (c4_5_m4_7 true)

private theorem c5_5_m2_m2 (s : Bool) :
    flight 5 (basis s) ⟨5,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-2,-2⟩ ⟨5,-2,-3⟩ ⟨5,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_m3 false) (c4_5_m2_m1 false)
  | true => exact explicitParents 4 true ⟨5,-2,-2⟩ ⟨5,-2,-3⟩ ⟨5,-2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_m3 true) (c4_5_m2_m1 true)

private theorem c5_5_m2_0 (s : Bool) :
    flight 5 (basis s) ⟨5,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-2,0⟩ ⟨5,-2,-1⟩ ⟨5,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_m1 false) (c4_5_m2_1 false)
  | true => exact explicitParents 4 true ⟨5,-2,0⟩ ⟨5,-2,-1⟩ ⟨5,-2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_m1 true) (c4_5_m2_1 true)

private theorem c5_5_m2_2 (s : Bool) :
    flight 5 (basis s) ⟨5,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-2,2⟩ ⟨5,-2,1⟩ ⟨5,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_1 false) (c4_5_m2_3 false)
  | true => exact explicitParents 4 true ⟨5,-2,2⟩ ⟨5,-2,1⟩ ⟨5,-2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_1 true) (c4_5_m2_3 true)

private theorem c5_5_m2_4 (s : Bool) :
    flight 5 (basis s) ⟨5,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-2,4⟩ ⟨5,-2,3⟩ ⟨5,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_3 false) (c4_5_m2_5 false)
  | true => exact explicitParents 4 true ⟨5,-2,4⟩ ⟨5,-2,3⟩ ⟨5,-2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_3 true) (c4_5_m2_5 true)

private theorem c5_5_m2_6 (s : Bool) :
    flight 5 (basis s) ⟨5,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,-2,6⟩ ⟨5,-2,5⟩ ⟨5,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_5 false) (c4_5_m2_7 false)
  | true => exact explicitParents 4 true ⟨5,-2,6⟩ ⟨5,-2,5⟩ ⟨5,-2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_m2_5 true) (c4_5_m2_7 true)

private theorem c5_5_0_m2 (s : Bool) :
    flight 5 (basis s) ⟨5,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,0,-2⟩ ⟨5,0,-3⟩ ⟨5,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_m3 false) (c4_5_0_m1 false)
  | true => exact explicitParents 4 true ⟨5,0,-2⟩ ⟨5,0,-3⟩ ⟨5,0,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_m3 true) (c4_5_0_m1 true)

private theorem c5_5_0_0 (s : Bool) :
    flight 5 (basis s) ⟨5,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,0,0⟩ ⟨5,0,-1⟩ ⟨5,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_m1 false) (c4_5_0_1 false)
  | true => exact explicitParents 4 true ⟨5,0,0⟩ ⟨5,0,-1⟩ ⟨5,0,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_m1 true) (c4_5_0_1 true)

private theorem c5_5_0_2 (s : Bool) :
    flight 5 (basis s) ⟨5,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,0,2⟩ ⟨5,0,1⟩ ⟨5,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_1 false) (c4_5_0_3 false)
  | true => exact explicitParents 4 true ⟨5,0,2⟩ ⟨5,0,1⟩ ⟨5,0,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_1 true) (c4_5_0_3 true)

private theorem c5_5_0_4 (s : Bool) :
    flight 5 (basis s) ⟨5,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,0,4⟩ ⟨5,0,3⟩ ⟨5,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_3 false) (c4_5_0_5 false)
  | true => exact explicitParents 4 true ⟨5,0,4⟩ ⟨5,0,3⟩ ⟨5,0,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_3 true) (c4_5_0_5 true)

private theorem c5_5_0_6 (s : Bool) :
    flight 5 (basis s) ⟨5,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,0,6⟩ ⟨5,0,5⟩ ⟨5,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_5 false) (c4_5_0_7 false)
  | true => exact explicitParents 4 true ⟨5,0,6⟩ ⟨5,0,5⟩ ⟨5,0,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_0_5 true) (c4_5_0_7 true)

private theorem c5_5_2_m2 (s : Bool) :
    flight 5 (basis s) ⟨5,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,2,-2⟩ ⟨5,2,-3⟩ ⟨5,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_m3 false) (c4_5_2_m1 false)
  | true => exact explicitParents 4 true ⟨5,2,-2⟩ ⟨5,2,-3⟩ ⟨5,2,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_m3 true) (c4_5_2_m1 true)

private theorem c5_5_2_0 (s : Bool) :
    flight 5 (basis s) ⟨5,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,2,0⟩ ⟨5,2,-1⟩ ⟨5,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_m1 false) (c4_5_2_1 false)
  | true => exact explicitParents 4 true ⟨5,2,0⟩ ⟨5,2,-1⟩ ⟨5,2,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_m1 true) (c4_5_2_1 true)

private theorem c5_5_2_2 (s : Bool) :
    flight 5 (basis s) ⟨5,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,2,2⟩ ⟨5,2,1⟩ ⟨5,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_1 false) (c4_5_2_3 false)
  | true => exact explicitParents 4 true ⟨5,2,2⟩ ⟨5,2,1⟩ ⟨5,2,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_1 true) (c4_5_2_3 true)

private theorem c5_5_2_4 (s : Bool) :
    flight 5 (basis s) ⟨5,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,2,4⟩ ⟨5,2,3⟩ ⟨5,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_3 false) (c4_5_2_5 false)
  | true => exact explicitParents 4 true ⟨5,2,4⟩ ⟨5,2,3⟩ ⟨5,2,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_3 true) (c4_5_2_5 true)

private theorem c5_5_2_6 (s : Bool) :
    flight 5 (basis s) ⟨5,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,2,6⟩ ⟨5,2,5⟩ ⟨5,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_5 false) (c4_5_2_7 false)
  | true => exact explicitParents 4 true ⟨5,2,6⟩ ⟨5,2,5⟩ ⟨5,2,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_2_5 true) (c4_5_2_7 true)

private theorem c5_5_4_m2 (s : Bool) :
    flight 5 (basis s) ⟨5,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,4,-2⟩ ⟨5,4,-3⟩ ⟨5,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_m3 false) (c4_5_4_m1 false)
  | true => exact explicitParents 4 true ⟨5,4,-2⟩ ⟨5,4,-3⟩ ⟨5,4,-1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_m3 true) (c4_5_4_m1 true)

private theorem c5_5_4_0 (s : Bool) :
    flight 5 (basis s) ⟨5,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,4,0⟩ ⟨5,4,-1⟩ ⟨5,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_m1 false) (c4_5_4_1 false)
  | true => exact explicitParents 4 true ⟨5,4,0⟩ ⟨5,4,-1⟩ ⟨5,4,1⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_m1 true) (c4_5_4_1 true)

private theorem c5_5_4_2 (s : Bool) :
    flight 5 (basis s) ⟨5,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,4,2⟩ ⟨5,4,1⟩ ⟨5,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_1 false) (c4_5_4_3 false)
  | true => exact explicitParents 4 true ⟨5,4,2⟩ ⟨5,4,1⟩ ⟨5,4,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_1 true) (c4_5_4_3 true)

private theorem c5_5_4_4 (s : Bool) :
    flight 5 (basis s) ⟨5,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,4,4⟩ ⟨5,4,3⟩ ⟨5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_3 false) (c4_5_4_5 false)
  | true => exact explicitParents 4 true ⟨5,4,4⟩ ⟨5,4,3⟩ ⟨5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_3 true) (c4_5_4_5 true)

private theorem c5_5_4_6 (s : Bool) :
    flight 5 (basis s) ⟨5,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 4 false ⟨5,4,6⟩ ⟨5,4,5⟩ ⟨5,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_5 false) (c4_5_4_7 false)
  | true => exact explicitParents 4 true ⟨5,4,6⟩ ⟨5,4,5⟩ ⟨5,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c4_5_4_5 true) (c4_5_4_7 true)

private theorem c6_m4_m4_m2 (s : Bool) :
    flight 6 (basis s) ⟨-4,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-4,-2⟩ ⟨-5,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_m2 false) (c5_m3_m4_m2 false)
  | true => exact explicitParents 5 true ⟨-4,-4,-2⟩ ⟨-5,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_m2 true) (c5_m3_m4_m2 true)

private theorem c6_m4_m4_0 (s : Bool) :
    flight 6 (basis s) ⟨-4,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-4,0⟩ ⟨-5,-4,0⟩ ⟨-3,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_0 false) (c5_m3_m4_0 false)
  | true => exact explicitParents 5 true ⟨-4,-4,0⟩ ⟨-5,-4,0⟩ ⟨-3,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_0 true) (c5_m3_m4_0 true)

private theorem c6_m4_m4_2 (s : Bool) :
    flight 6 (basis s) ⟨-4,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-4,2⟩ ⟨-5,-4,2⟩ ⟨-3,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_2 false) (c5_m3_m4_2 false)
  | true => exact explicitParents 5 true ⟨-4,-4,2⟩ ⟨-5,-4,2⟩ ⟨-3,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_2 true) (c5_m3_m4_2 true)

private theorem c6_m4_m4_4 (s : Bool) :
    flight 6 (basis s) ⟨-4,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-4,4⟩ ⟨-5,-4,4⟩ ⟨-3,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_4 false) (c5_m3_m4_4 false)
  | true => exact explicitParents 5 true ⟨-4,-4,4⟩ ⟨-5,-4,4⟩ ⟨-3,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_4 true) (c5_m3_m4_4 true)

private theorem c6_m4_m4_6 (s : Bool) :
    flight 6 (basis s) ⟨-4,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-4,6⟩ ⟨-5,-4,6⟩ ⟨-3,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_6 false) (c5_m3_m4_6 false)
  | true => exact explicitParents 5 true ⟨-4,-4,6⟩ ⟨-5,-4,6⟩ ⟨-3,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m4_6 true) (c5_m3_m4_6 true)

private theorem c6_m4_m2_m2 (s : Bool) :
    flight 6 (basis s) ⟨-4,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-2,-2⟩ ⟨-5,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_m2 false) (c5_m3_m2_m2 false)
  | true => exact explicitParents 5 true ⟨-4,-2,-2⟩ ⟨-5,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_m2 true) (c5_m3_m2_m2 true)

private theorem c6_m4_m2_0 (s : Bool) :
    flight 6 (basis s) ⟨-4,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-2,0⟩ ⟨-5,-2,0⟩ ⟨-3,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_0 false) (c5_m3_m2_0 false)
  | true => exact explicitParents 5 true ⟨-4,-2,0⟩ ⟨-5,-2,0⟩ ⟨-3,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_0 true) (c5_m3_m2_0 true)

private theorem c6_m4_m2_2 (s : Bool) :
    flight 6 (basis s) ⟨-4,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-2,2⟩ ⟨-5,-2,2⟩ ⟨-3,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_2 false) (c5_m3_m2_2 false)
  | true => exact explicitParents 5 true ⟨-4,-2,2⟩ ⟨-5,-2,2⟩ ⟨-3,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_2 true) (c5_m3_m2_2 true)

private theorem c6_m4_m2_4 (s : Bool) :
    flight 6 (basis s) ⟨-4,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-2,4⟩ ⟨-5,-2,4⟩ ⟨-3,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_4 false) (c5_m3_m2_4 false)
  | true => exact explicitParents 5 true ⟨-4,-2,4⟩ ⟨-5,-2,4⟩ ⟨-3,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_4 true) (c5_m3_m2_4 true)

private theorem c6_m4_m2_6 (s : Bool) :
    flight 6 (basis s) ⟨-4,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,-2,6⟩ ⟨-5,-2,6⟩ ⟨-3,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_6 false) (c5_m3_m2_6 false)
  | true => exact explicitParents 5 true ⟨-4,-2,6⟩ ⟨-5,-2,6⟩ ⟨-3,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_m2_6 true) (c5_m3_m2_6 true)

private theorem c6_m4_0_m2 (s : Bool) :
    flight 6 (basis s) ⟨-4,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,0,-2⟩ ⟨-5,0,-2⟩ ⟨-3,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_m2 false) (c5_m3_0_m2 false)
  | true => exact explicitParents 5 true ⟨-4,0,-2⟩ ⟨-5,0,-2⟩ ⟨-3,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_m2 true) (c5_m3_0_m2 true)

private theorem c6_m4_0_0 (s : Bool) :
    flight 6 (basis s) ⟨-4,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,0,0⟩ ⟨-5,0,0⟩ ⟨-3,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_0 false) (c5_m3_0_0 false)
  | true => exact explicitParents 5 true ⟨-4,0,0⟩ ⟨-5,0,0⟩ ⟨-3,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_0 true) (c5_m3_0_0 true)

private theorem c6_m4_0_2 (s : Bool) :
    flight 6 (basis s) ⟨-4,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,0,2⟩ ⟨-5,0,2⟩ ⟨-3,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_2 false) (c5_m3_0_2 false)
  | true => exact explicitParents 5 true ⟨-4,0,2⟩ ⟨-5,0,2⟩ ⟨-3,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_2 true) (c5_m3_0_2 true)

private theorem c6_m4_0_4 (s : Bool) :
    flight 6 (basis s) ⟨-4,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,0,4⟩ ⟨-5,0,4⟩ ⟨-3,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_4 false) (c5_m3_0_4 false)
  | true => exact explicitParents 5 true ⟨-4,0,4⟩ ⟨-5,0,4⟩ ⟨-3,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_4 true) (c5_m3_0_4 true)

private theorem c6_m4_0_6 (s : Bool) :
    flight 6 (basis s) ⟨-4,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,0,6⟩ ⟨-5,0,6⟩ ⟨-3,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_6 false) (c5_m3_0_6 false)
  | true => exact explicitParents 5 true ⟨-4,0,6⟩ ⟨-5,0,6⟩ ⟨-3,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_0_6 true) (c5_m3_0_6 true)

private theorem c6_m4_2_m2 (s : Bool) :
    flight 6 (basis s) ⟨-4,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,2,-2⟩ ⟨-5,2,-2⟩ ⟨-3,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_m2 false) (c5_m3_2_m2 false)
  | true => exact explicitParents 5 true ⟨-4,2,-2⟩ ⟨-5,2,-2⟩ ⟨-3,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_m2 true) (c5_m3_2_m2 true)

private theorem c6_m4_2_0 (s : Bool) :
    flight 6 (basis s) ⟨-4,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,2,0⟩ ⟨-5,2,0⟩ ⟨-3,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_0 false) (c5_m3_2_0 false)
  | true => exact explicitParents 5 true ⟨-4,2,0⟩ ⟨-5,2,0⟩ ⟨-3,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_0 true) (c5_m3_2_0 true)

private theorem c6_m4_2_2 (s : Bool) :
    flight 6 (basis s) ⟨-4,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,2,2⟩ ⟨-5,2,2⟩ ⟨-3,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_2 false) (c5_m3_2_2 false)
  | true => exact explicitParents 5 true ⟨-4,2,2⟩ ⟨-5,2,2⟩ ⟨-3,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_2 true) (c5_m3_2_2 true)

private theorem c6_m4_2_4 (s : Bool) :
    flight 6 (basis s) ⟨-4,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,2,4⟩ ⟨-5,2,4⟩ ⟨-3,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_4 false) (c5_m3_2_4 false)
  | true => exact explicitParents 5 true ⟨-4,2,4⟩ ⟨-5,2,4⟩ ⟨-3,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_4 true) (c5_m3_2_4 true)

private theorem c6_m4_2_6 (s : Bool) :
    flight 6 (basis s) ⟨-4,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,2,6⟩ ⟨-5,2,6⟩ ⟨-3,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_6 false) (c5_m3_2_6 false)
  | true => exact explicitParents 5 true ⟨-4,2,6⟩ ⟨-5,2,6⟩ ⟨-3,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_2_6 true) (c5_m3_2_6 true)

private theorem c6_m4_4_m2 (s : Bool) :
    flight 6 (basis s) ⟨-4,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,4,-2⟩ ⟨-5,4,-2⟩ ⟨-3,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_m2 false) (c5_m3_4_m2 false)
  | true => exact explicitParents 5 true ⟨-4,4,-2⟩ ⟨-5,4,-2⟩ ⟨-3,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_m2 true) (c5_m3_4_m2 true)

private theorem c6_m4_4_0 (s : Bool) :
    flight 6 (basis s) ⟨-4,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,4,0⟩ ⟨-5,4,0⟩ ⟨-3,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_0 false) (c5_m3_4_0 false)
  | true => exact explicitParents 5 true ⟨-4,4,0⟩ ⟨-5,4,0⟩ ⟨-3,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_0 true) (c5_m3_4_0 true)

private theorem c6_m4_4_2 (s : Bool) :
    flight 6 (basis s) ⟨-4,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,4,2⟩ ⟨-5,4,2⟩ ⟨-3,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_2 false) (c5_m3_4_2 false)
  | true => exact explicitParents 5 true ⟨-4,4,2⟩ ⟨-5,4,2⟩ ⟨-3,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_2 true) (c5_m3_4_2 true)

private theorem c6_m4_4_4 (s : Bool) :
    flight 6 (basis s) ⟨-4,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,4,4⟩ ⟨-5,4,4⟩ ⟨-3,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_4 false) (c5_m3_4_4 false)
  | true => exact explicitParents 5 true ⟨-4,4,4⟩ ⟨-5,4,4⟩ ⟨-3,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_4 true) (c5_m3_4_4 true)

private theorem c6_m4_4_6 (s : Bool) :
    flight 6 (basis s) ⟨-4,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-4,4,6⟩ ⟨-5,4,6⟩ ⟨-3,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_6 false) (c5_m3_4_6 false)
  | true => exact explicitParents 5 true ⟨-4,4,6⟩ ⟨-5,4,6⟩ ⟨-3,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m5_4_6 true) (c5_m3_4_6 true)

private theorem c6_m2_m4_m2 (s : Bool) :
    flight 6 (basis s) ⟨-2,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_m2 false) (c5_m1_m4_m2 false)
  | true => exact explicitParents 5 true ⟨-2,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_m2 true) (c5_m1_m4_m2 true)

private theorem c6_m2_m4_0 (s : Bool) :
    flight 6 (basis s) ⟨-2,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-4,0⟩ ⟨-3,-4,0⟩ ⟨-1,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_0 false) (c5_m1_m4_0 false)
  | true => exact explicitParents 5 true ⟨-2,-4,0⟩ ⟨-3,-4,0⟩ ⟨-1,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_0 true) (c5_m1_m4_0 true)

private theorem c6_m2_m4_2 (s : Bool) :
    flight 6 (basis s) ⟨-2,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-4,2⟩ ⟨-3,-4,2⟩ ⟨-1,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_2 false) (c5_m1_m4_2 false)
  | true => exact explicitParents 5 true ⟨-2,-4,2⟩ ⟨-3,-4,2⟩ ⟨-1,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_2 true) (c5_m1_m4_2 true)

private theorem c6_m2_m4_4 (s : Bool) :
    flight 6 (basis s) ⟨-2,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-4,4⟩ ⟨-3,-4,4⟩ ⟨-1,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_4 false) (c5_m1_m4_4 false)
  | true => exact explicitParents 5 true ⟨-2,-4,4⟩ ⟨-3,-4,4⟩ ⟨-1,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_4 true) (c5_m1_m4_4 true)

private theorem c6_m2_m4_6 (s : Bool) :
    flight 6 (basis s) ⟨-2,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-4,6⟩ ⟨-3,-4,6⟩ ⟨-1,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_6 false) (c5_m1_m4_6 false)
  | true => exact explicitParents 5 true ⟨-2,-4,6⟩ ⟨-3,-4,6⟩ ⟨-1,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m4_6 true) (c5_m1_m4_6 true)

private theorem c6_m2_m2_m2 (s : Bool) :
    flight 6 (basis s) ⟨-2,-2,-2⟩ = (if s then ⟨0,0,0,-1⟩ else ⟨0,0,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c5_m3_m2_m2 false) (c5_m1_m2_m2 false)
  | true => exact explicitParents 5 true ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩ rfl rfl (c5_m3_m2_m2 true) (c5_m1_m2_m2 true)

private theorem c6_m2_m2_0 (s : Bool) :
    flight 6 (basis s) ⟨-2,-2,0⟩ = (if s then ⟨0,0,-2,0⟩ else ⟨0,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,1,-1,0⟩ rfl rfl (c5_m3_m2_0 false) (c5_m1_m2_0 false)
  | true => exact explicitParents 5 true ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,-1⟩ rfl rfl (c5_m3_m2_0 true) (c5_m1_m2_0 true)

private theorem c6_m2_m2_2 (s : Bool) :
    flight 6 (basis s) ⟨-2,-2,2⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,1,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-2,2⟩ ⟨-3,-2,2⟩ ⟨-1,-2,2⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c5_m3_m2_2 false) (c5_m1_m2_2 false)
  | true => exact explicitParents 5 true ⟨-2,-2,2⟩ ⟨-3,-2,2⟩ ⟨-1,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c5_m3_m2_2 true) (c5_m1_m2_2 true)

private theorem c6_m2_m2_4 (s : Bool) :
    flight 6 (basis s) ⟨-2,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-2,4⟩ ⟨-3,-2,4⟩ ⟨-1,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m2_4 false) (c5_m1_m2_4 false)
  | true => exact explicitParents 5 true ⟨-2,-2,4⟩ ⟨-3,-2,4⟩ ⟨-1,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m2_4 true) (c5_m1_m2_4 true)

private theorem c6_m2_m2_6 (s : Bool) :
    flight 6 (basis s) ⟨-2,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,-2,6⟩ ⟨-3,-2,6⟩ ⟨-1,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m2_6 false) (c5_m1_m2_6 false)
  | true => exact explicitParents 5 true ⟨-2,-2,6⟩ ⟨-3,-2,6⟩ ⟨-1,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_m2_6 true) (c5_m1_m2_6 true)

private theorem c6_m2_0_m2 (s : Bool) :
    flight 6 (basis s) ⟨-2,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,0,-2⟩ ⟨-3,0,-2⟩ ⟨-1,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,-2,0⟩ rfl rfl (c5_m3_0_m2 false) (c5_m1_0_m2 false)
  | true => exact explicitParents 5 true ⟨-2,0,-2⟩ ⟨-3,0,-2⟩ ⟨-1,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_m2 true) (c5_m1_0_m2 true)

private theorem c6_m2_0_0 (s : Bool) :
    flight 6 (basis s) ⟨-2,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_0 false) (c5_m1_0_0 false)
  | true => exact explicitParents 5 true ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-2,-2,0⟩ rfl rfl (c5_m3_0_0 true) (c5_m1_0_0 true)

private theorem c6_m2_0_2 (s : Bool) :
    flight 6 (basis s) ⟨-2,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,0,2⟩ ⟨-3,0,2⟩ ⟨-1,0,2⟩ ⟨0,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c5_m3_0_2 false) (c5_m1_0_2 false)
  | true => exact explicitParents 5 true ⟨-2,0,2⟩ ⟨-3,0,2⟩ ⟨-1,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_2 true) (c5_m1_0_2 true)

private theorem c6_m2_0_4 (s : Bool) :
    flight 6 (basis s) ⟨-2,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,0,4⟩ ⟨-3,0,4⟩ ⟨-1,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_4 false) (c5_m1_0_4 false)
  | true => exact explicitParents 5 true ⟨-2,0,4⟩ ⟨-3,0,4⟩ ⟨-1,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_4 true) (c5_m1_0_4 true)

private theorem c6_m2_0_6 (s : Bool) :
    flight 6 (basis s) ⟨-2,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,0,6⟩ ⟨-3,0,6⟩ ⟨-1,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_6 false) (c5_m1_0_6 false)
  | true => exact explicitParents 5 true ⟨-2,0,6⟩ ⟨-3,0,6⟩ ⟨-1,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_0_6 true) (c5_m1_0_6 true)

private theorem c6_m2_2_m2 (s : Bool) :
    flight 6 (basis s) ⟨-2,2,-2⟩ = (if s then ⟨0,0,0,-1⟩ else ⟨0,0,1,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,2,-2⟩ ⟨-3,2,-2⟩ ⟨-1,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩ rfl rfl (c5_m3_2_m2 false) (c5_m1_2_m2 false)
  | true => exact explicitParents 5 true ⟨-2,2,-2⟩ ⟨-3,2,-2⟩ ⟨-1,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩ rfl rfl (c5_m3_2_m2 true) (c5_m1_2_m2 true)

private theorem c6_m2_2_0 (s : Bool) :
    flight 6 (basis s) ⟨-2,2,0⟩ = (if s then ⟨0,0,2,0⟩ else ⟨0,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,2,0⟩ ⟨-3,2,0⟩ ⟨-1,2,0⟩ ⟨0,0,0,0⟩ ⟨0,1,-1,0⟩ rfl rfl (c5_m3_2_0 false) (c5_m1_2_0 false)
  | true => exact explicitParents 5 true ⟨-2,2,0⟩ ⟨-3,2,0⟩ ⟨-1,2,0⟩ ⟨0,0,0,0⟩ ⟨1,0,0,1⟩ rfl rfl (c5_m3_2_0 true) (c5_m1_2_0 true)

private theorem c6_m2_2_2 (s : Bool) :
    flight 6 (basis s) ⟨-2,2,2⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,2,2⟩ ⟨-3,2,2⟩ ⟨-1,2,2⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c5_m3_2_2 false) (c5_m1_2_2 false)
  | true => exact explicitParents 5 true ⟨-2,2,2⟩ ⟨-3,2,2⟩ ⟨-1,2,2⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c5_m3_2_2 true) (c5_m1_2_2 true)

private theorem c6_m2_2_4 (s : Bool) :
    flight 6 (basis s) ⟨-2,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,2,4⟩ ⟨-3,2,4⟩ ⟨-1,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_2_4 false) (c5_m1_2_4 false)
  | true => exact explicitParents 5 true ⟨-2,2,4⟩ ⟨-3,2,4⟩ ⟨-1,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_2_4 true) (c5_m1_2_4 true)

private theorem c6_m2_2_6 (s : Bool) :
    flight 6 (basis s) ⟨-2,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,2,6⟩ ⟨-3,2,6⟩ ⟨-1,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_2_6 false) (c5_m1_2_6 false)
  | true => exact explicitParents 5 true ⟨-2,2,6⟩ ⟨-3,2,6⟩ ⟨-1,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_2_6 true) (c5_m1_2_6 true)

private theorem c6_m2_4_m2 (s : Bool) :
    flight 6 (basis s) ⟨-2,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,4,-2⟩ ⟨-3,4,-2⟩ ⟨-1,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_m2 false) (c5_m1_4_m2 false)
  | true => exact explicitParents 5 true ⟨-2,4,-2⟩ ⟨-3,4,-2⟩ ⟨-1,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_m2 true) (c5_m1_4_m2 true)

private theorem c6_m2_4_0 (s : Bool) :
    flight 6 (basis s) ⟨-2,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,4,0⟩ ⟨-3,4,0⟩ ⟨-1,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_0 false) (c5_m1_4_0 false)
  | true => exact explicitParents 5 true ⟨-2,4,0⟩ ⟨-3,4,0⟩ ⟨-1,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_0 true) (c5_m1_4_0 true)

private theorem c6_m2_4_2 (s : Bool) :
    flight 6 (basis s) ⟨-2,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,4,2⟩ ⟨-3,4,2⟩ ⟨-1,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_2 false) (c5_m1_4_2 false)
  | true => exact explicitParents 5 true ⟨-2,4,2⟩ ⟨-3,4,2⟩ ⟨-1,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_2 true) (c5_m1_4_2 true)

private theorem c6_m2_4_4 (s : Bool) :
    flight 6 (basis s) ⟨-2,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,4,4⟩ ⟨-3,4,4⟩ ⟨-1,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_4 false) (c5_m1_4_4 false)
  | true => exact explicitParents 5 true ⟨-2,4,4⟩ ⟨-3,4,4⟩ ⟨-1,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_4 true) (c5_m1_4_4 true)

private theorem c6_m2_4_6 (s : Bool) :
    flight 6 (basis s) ⟨-2,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨-2,4,6⟩ ⟨-3,4,6⟩ ⟨-1,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_6 false) (c5_m1_4_6 false)
  | true => exact explicitParents 5 true ⟨-2,4,6⟩ ⟨-3,4,6⟩ ⟨-1,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m3_4_6 true) (c5_m1_4_6 true)

private theorem c6_0_m4_m2 (s : Bool) :
    flight 6 (basis s) ⟨0,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨1,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_m2 false) (c5_1_m4_m2 false)
  | true => exact explicitParents 5 true ⟨0,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨1,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_m2 true) (c5_1_m4_m2 true)

private theorem c6_0_m4_0 (s : Bool) :
    flight 6 (basis s) ⟨0,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-4,0⟩ ⟨-1,-4,0⟩ ⟨1,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_0 false) (c5_1_m4_0 false)
  | true => exact explicitParents 5 true ⟨0,-4,0⟩ ⟨-1,-4,0⟩ ⟨1,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_0 true) (c5_1_m4_0 true)

private theorem c6_0_m4_2 (s : Bool) :
    flight 6 (basis s) ⟨0,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-4,2⟩ ⟨-1,-4,2⟩ ⟨1,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_2 false) (c5_1_m4_2 false)
  | true => exact explicitParents 5 true ⟨0,-4,2⟩ ⟨-1,-4,2⟩ ⟨1,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_2 true) (c5_1_m4_2 true)

private theorem c6_0_m4_4 (s : Bool) :
    flight 6 (basis s) ⟨0,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-4,4⟩ ⟨-1,-4,4⟩ ⟨1,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_4 false) (c5_1_m4_4 false)
  | true => exact explicitParents 5 true ⟨0,-4,4⟩ ⟨-1,-4,4⟩ ⟨1,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_4 true) (c5_1_m4_4 true)

private theorem c6_0_m4_6 (s : Bool) :
    flight 6 (basis s) ⟨0,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-4,6⟩ ⟨-1,-4,6⟩ ⟨1,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_6 false) (c5_1_m4_6 false)
  | true => exact explicitParents 5 true ⟨0,-4,6⟩ ⟨-1,-4,6⟩ ⟨1,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m4_6 true) (c5_1_m4_6 true)

private theorem c6_0_m2_m2 (s : Bool) :
    flight 6 (basis s) ⟨0,-2,-2⟩ = (if s then ⟨0,1,-1,0⟩ else ⟨1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩ ⟨0,0,0,-1⟩ ⟨0,0,-1,0⟩ rfl rfl (c5_m1_m2_m2 false) (c5_1_m2_m2 false)
  | true => exact explicitParents 5 true ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩ ⟨0,0,1,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c5_m1_m2_m2 true) (c5_1_m2_m2 true)

private theorem c6_0_m2_0 (s : Bool) :
    flight 6 (basis s) ⟨0,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩ ⟨0,1,-1,0⟩ ⟨1,0,0,-1⟩ rfl rfl (c5_m1_m2_0 false) (c5_1_m2_0 false)
  | true => exact explicitParents 5 true ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩ ⟨-1,0,0,-1⟩ ⟨0,1,1,0⟩ rfl rfl (c5_m1_m2_0 true) (c5_1_m2_0 true)

private theorem c6_0_m2_2 (s : Bool) :
    flight 6 (basis s) ⟨0,-2,2⟩ = (if s then ⟨0,1,-1,0⟩ else ⟨1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-2,2⟩ ⟨-1,-2,2⟩ ⟨1,-2,2⟩ ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c5_m1_m2_2 false) (c5_1_m2_2 false)
  | true => exact explicitParents 5 true ⟨0,-2,2⟩ ⟨-1,-2,2⟩ ⟨1,-2,2⟩ ⟨0,1,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c5_m1_m2_2 true) (c5_1_m2_2 true)

private theorem c6_0_m2_4 (s : Bool) :
    flight 6 (basis s) ⟨0,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-2,4⟩ ⟨-1,-2,4⟩ ⟨1,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m2_4 false) (c5_1_m2_4 false)
  | true => exact explicitParents 5 true ⟨0,-2,4⟩ ⟨-1,-2,4⟩ ⟨1,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m2_4 true) (c5_1_m2_4 true)

private theorem c6_0_m2_6 (s : Bool) :
    flight 6 (basis s) ⟨0,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,-2,6⟩ ⟨-1,-2,6⟩ ⟨1,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m2_6 false) (c5_1_m2_6 false)
  | true => exact explicitParents 5 true ⟨0,-2,6⟩ ⟨-1,-2,6⟩ ⟨1,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_m2_6 true) (c5_1_m2_6 true)

private theorem c6_0_0_m2 (s : Bool) :
    flight 6 (basis s) ⟨0,0,-2⟩ = (if s then ⟨0,0,0,-2⟩ else ⟨0,-2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,0,-2⟩ ⟨-1,0,-2⟩ ⟨1,0,-2⟩ ⟨0,0,-2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_m2 false) (c5_1_0_m2 false)
  | true => exact explicitParents 5 true ⟨0,0,-2⟩ ⟨-1,0,-2⟩ ⟨1,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,2,0⟩ rfl rfl (c5_m1_0_m2 true) (c5_1_0_m2 true)

private theorem c6_0_0_0 (s : Bool) :
    flight 6 (basis s) ⟨0,0,0⟩ = (if s then ⟨0,-4,0,0⟩ else ⟨0,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-2,2,0⟩ rfl rfl (c5_m1_0_0 false) (c5_1_0_0 false)
  | true => exact explicitParents 5 true ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩ ⟨0,-2,-2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_0 true) (c5_1_0_0 true)

private theorem c6_0_0_2 (s : Bool) :
    flight 6 (basis s) ⟨0,0,2⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_2 false) (c5_1_0_2 false)
  | true => exact explicitParents 5 true ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨0,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c5_m1_0_2 true) (c5_1_0_2 true)

private theorem c6_0_0_4 (s : Bool) :
    flight 6 (basis s) ⟨0,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,0,4⟩ ⟨-1,0,4⟩ ⟨1,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_4 false) (c5_1_0_4 false)
  | true => exact explicitParents 5 true ⟨0,0,4⟩ ⟨-1,0,4⟩ ⟨1,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_4 true) (c5_1_0_4 true)

private theorem c6_0_0_6 (s : Bool) :
    flight 6 (basis s) ⟨0,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,0,6⟩ ⟨-1,0,6⟩ ⟨1,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_6 false) (c5_1_0_6 false)
  | true => exact explicitParents 5 true ⟨0,0,6⟩ ⟨-1,0,6⟩ ⟨1,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_0_6 true) (c5_1_0_6 true)

private theorem c6_0_2_m2 (s : Bool) :
    flight 6 (basis s) ⟨0,2,-2⟩ = (if s then ⟨0,1,1,0⟩ else ⟨-1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,2,-2⟩ ⟨-1,2,-2⟩ ⟨1,2,-2⟩ ⟨0,0,0,1⟩ ⟨0,0,-1,0⟩ rfl rfl (c5_m1_2_m2 false) (c5_1_2_m2 false)
  | true => exact explicitParents 5 true ⟨0,2,-2⟩ ⟨-1,2,-2⟩ ⟨1,2,-2⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩ rfl rfl (c5_m1_2_m2 true) (c5_1_2_m2 true)

private theorem c6_0_2_0 (s : Bool) :
    flight 6 (basis s) ⟨0,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩ ⟨0,1,-1,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c5_m1_2_0 false) (c5_1_2_0 false)
  | true => exact explicitParents 5 true ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩ ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ rfl rfl (c5_m1_2_0 true) (c5_1_2_0 true)

private theorem c6_0_2_2 (s : Bool) :
    flight 6 (basis s) ⟨0,2,2⟩ = (if s then ⟨0,1,1,0⟩ else ⟨-1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,2,2⟩ ⟨-1,2,2⟩ ⟨1,2,2⟩ ⟨-1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c5_m1_2_2 false) (c5_1_2_2 false)
  | true => exact explicitParents 5 true ⟨0,2,2⟩ ⟨-1,2,2⟩ ⟨1,2,2⟩ ⟨0,1,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c5_m1_2_2 true) (c5_1_2_2 true)

private theorem c6_0_2_4 (s : Bool) :
    flight 6 (basis s) ⟨0,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,2,4⟩ ⟨-1,2,4⟩ ⟨1,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_2_4 false) (c5_1_2_4 false)
  | true => exact explicitParents 5 true ⟨0,2,4⟩ ⟨-1,2,4⟩ ⟨1,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_2_4 true) (c5_1_2_4 true)

private theorem c6_0_2_6 (s : Bool) :
    flight 6 (basis s) ⟨0,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,2,6⟩ ⟨-1,2,6⟩ ⟨1,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_2_6 false) (c5_1_2_6 false)
  | true => exact explicitParents 5 true ⟨0,2,6⟩ ⟨-1,2,6⟩ ⟨1,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_2_6 true) (c5_1_2_6 true)

private theorem c6_0_4_m2 (s : Bool) :
    flight 6 (basis s) ⟨0,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,4,-2⟩ ⟨-1,4,-2⟩ ⟨1,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_m2 false) (c5_1_4_m2 false)
  | true => exact explicitParents 5 true ⟨0,4,-2⟩ ⟨-1,4,-2⟩ ⟨1,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_m2 true) (c5_1_4_m2 true)

private theorem c6_0_4_0 (s : Bool) :
    flight 6 (basis s) ⟨0,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,4,0⟩ ⟨-1,4,0⟩ ⟨1,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_0 false) (c5_1_4_0 false)
  | true => exact explicitParents 5 true ⟨0,4,0⟩ ⟨-1,4,0⟩ ⟨1,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_0 true) (c5_1_4_0 true)

private theorem c6_0_4_2 (s : Bool) :
    flight 6 (basis s) ⟨0,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,4,2⟩ ⟨-1,4,2⟩ ⟨1,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_2 false) (c5_1_4_2 false)
  | true => exact explicitParents 5 true ⟨0,4,2⟩ ⟨-1,4,2⟩ ⟨1,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_2 true) (c5_1_4_2 true)

private theorem c6_0_4_4 (s : Bool) :
    flight 6 (basis s) ⟨0,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,4,4⟩ ⟨-1,4,4⟩ ⟨1,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_4 false) (c5_1_4_4 false)
  | true => exact explicitParents 5 true ⟨0,4,4⟩ ⟨-1,4,4⟩ ⟨1,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_4 true) (c5_1_4_4 true)

private theorem c6_0_4_6 (s : Bool) :
    flight 6 (basis s) ⟨0,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨0,4,6⟩ ⟨-1,4,6⟩ ⟨1,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_6 false) (c5_1_4_6 false)
  | true => exact explicitParents 5 true ⟨0,4,6⟩ ⟨-1,4,6⟩ ⟨1,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_m1_4_6 true) (c5_1_4_6 true)

private theorem c6_2_m4_m2 (s : Bool) :
    flight 6 (basis s) ⟨2,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-4,-2⟩ ⟨1,-4,-2⟩ ⟨3,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_m2 false) (c5_3_m4_m2 false)
  | true => exact explicitParents 5 true ⟨2,-4,-2⟩ ⟨1,-4,-2⟩ ⟨3,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_m2 true) (c5_3_m4_m2 true)

private theorem c6_2_m4_0 (s : Bool) :
    flight 6 (basis s) ⟨2,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-4,0⟩ ⟨1,-4,0⟩ ⟨3,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_0 false) (c5_3_m4_0 false)
  | true => exact explicitParents 5 true ⟨2,-4,0⟩ ⟨1,-4,0⟩ ⟨3,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_0 true) (c5_3_m4_0 true)

private theorem c6_2_m4_2 (s : Bool) :
    flight 6 (basis s) ⟨2,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-4,2⟩ ⟨1,-4,2⟩ ⟨3,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_2 false) (c5_3_m4_2 false)
  | true => exact explicitParents 5 true ⟨2,-4,2⟩ ⟨1,-4,2⟩ ⟨3,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_2 true) (c5_3_m4_2 true)

private theorem c6_2_m4_4 (s : Bool) :
    flight 6 (basis s) ⟨2,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-4,4⟩ ⟨1,-4,4⟩ ⟨3,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_4 false) (c5_3_m4_4 false)
  | true => exact explicitParents 5 true ⟨2,-4,4⟩ ⟨1,-4,4⟩ ⟨3,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_4 true) (c5_3_m4_4 true)

private theorem c6_2_m4_6 (s : Bool) :
    flight 6 (basis s) ⟨2,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-4,6⟩ ⟨1,-4,6⟩ ⟨3,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_6 false) (c5_3_m4_6 false)
  | true => exact explicitParents 5 true ⟨2,-4,6⟩ ⟨1,-4,6⟩ ⟨3,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m4_6 true) (c5_3_m4_6 true)

private theorem c6_2_m2_m2 (s : Bool) :
    flight 6 (basis s) ⟨2,-2,-2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_m2 false) (c5_3_m2_m2 false)
  | true => exact explicitParents 5 true ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩ ⟨0,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_m2 true) (c5_3_m2_m2 true)

private theorem c6_2_m2_0 (s : Bool) :
    flight 6 (basis s) ⟨2,-2,0⟩ = (if s then ⟨0,2,0,0⟩ else ⟨2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩ ⟨1,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_0 false) (c5_3_m2_0 false)
  | true => exact explicitParents 5 true ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_0 true) (c5_3_m2_0 true)

private theorem c6_2_m2_2 (s : Bool) :
    flight 6 (basis s) ⟨2,-2,2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-2,2⟩ ⟨1,-2,2⟩ ⟨3,-2,2⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_2 false) (c5_3_m2_2 false)
  | true => exact explicitParents 5 true ⟨2,-2,2⟩ ⟨1,-2,2⟩ ⟨3,-2,2⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_2 true) (c5_3_m2_2 true)

private theorem c6_2_m2_4 (s : Bool) :
    flight 6 (basis s) ⟨2,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-2,4⟩ ⟨1,-2,4⟩ ⟨3,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_4 false) (c5_3_m2_4 false)
  | true => exact explicitParents 5 true ⟨2,-2,4⟩ ⟨1,-2,4⟩ ⟨3,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_4 true) (c5_3_m2_4 true)

private theorem c6_2_m2_6 (s : Bool) :
    flight 6 (basis s) ⟨2,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,-2,6⟩ ⟨1,-2,6⟩ ⟨3,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_6 false) (c5_3_m2_6 false)
  | true => exact explicitParents 5 true ⟨2,-2,6⟩ ⟨1,-2,6⟩ ⟨3,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_m2_6 true) (c5_3_m2_6 true)

private theorem c6_2_0_m2 (s : Bool) :
    flight 6 (basis s) ⟨2,0,-2⟩ = (if s then ⟨0,2,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,0,-2⟩ ⟨1,0,-2⟩ ⟨3,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_m2 false) (c5_3_0_m2 false)
  | true => exact explicitParents 5 true ⟨2,0,-2⟩ ⟨1,0,-2⟩ ⟨3,0,-2⟩ ⟨0,0,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_m2 true) (c5_3_0_m2 true)

private theorem c6_2_0_0 (s : Bool) :
    flight 6 (basis s) ⟨2,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩ ⟨0,-2,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_0 false) (c5_3_0_0 false)
  | true => exact explicitParents 5 true ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_0 true) (c5_3_0_0 true)

private theorem c6_2_0_2 (s : Bool) :
    flight 6 (basis s) ⟨2,0,2⟩ = (if s then ⟨0,2,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,0,2⟩ ⟨1,0,2⟩ ⟨3,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_2 false) (c5_3_0_2 false)
  | true => exact explicitParents 5 true ⟨2,0,2⟩ ⟨1,0,2⟩ ⟨3,0,2⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_2 true) (c5_3_0_2 true)

private theorem c6_2_0_4 (s : Bool) :
    flight 6 (basis s) ⟨2,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,0,4⟩ ⟨1,0,4⟩ ⟨3,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_4 false) (c5_3_0_4 false)
  | true => exact explicitParents 5 true ⟨2,0,4⟩ ⟨1,0,4⟩ ⟨3,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_4 true) (c5_3_0_4 true)

private theorem c6_2_0_6 (s : Bool) :
    flight 6 (basis s) ⟨2,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,0,6⟩ ⟨1,0,6⟩ ⟨3,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_6 false) (c5_3_0_6 false)
  | true => exact explicitParents 5 true ⟨2,0,6⟩ ⟨1,0,6⟩ ⟨3,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_0_6 true) (c5_3_0_6 true)

private theorem c6_2_2_m2 (s : Bool) :
    flight 6 (basis s) ⟨2,2,-2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,2,-2⟩ ⟨1,2,-2⟩ ⟨3,2,-2⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_m2 false) (c5_3_2_m2 false)
  | true => exact explicitParents 5 true ⟨2,2,-2⟩ ⟨1,2,-2⟩ ⟨3,2,-2⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_m2 true) (c5_3_2_m2 true)

private theorem c6_2_2_0 (s : Bool) :
    flight 6 (basis s) ⟨2,2,0⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,2,0⟩ ⟨1,2,0⟩ ⟨3,2,0⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_0 false) (c5_3_2_0 false)
  | true => exact explicitParents 5 true ⟨2,2,0⟩ ⟨1,2,0⟩ ⟨3,2,0⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_0 true) (c5_3_2_0 true)

private theorem c6_2_2_2 (s : Bool) :
    flight 6 (basis s) ⟨2,2,2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,2,2⟩ ⟨1,2,2⟩ ⟨3,2,2⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_2 false) (c5_3_2_2 false)
  | true => exact explicitParents 5 true ⟨2,2,2⟩ ⟨1,2,2⟩ ⟨3,2,2⟩ ⟨1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_2 true) (c5_3_2_2 true)

private theorem c6_2_2_4 (s : Bool) :
    flight 6 (basis s) ⟨2,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,2,4⟩ ⟨1,2,4⟩ ⟨3,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_4 false) (c5_3_2_4 false)
  | true => exact explicitParents 5 true ⟨2,2,4⟩ ⟨1,2,4⟩ ⟨3,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_4 true) (c5_3_2_4 true)

private theorem c6_2_2_6 (s : Bool) :
    flight 6 (basis s) ⟨2,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,2,6⟩ ⟨1,2,6⟩ ⟨3,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_6 false) (c5_3_2_6 false)
  | true => exact explicitParents 5 true ⟨2,2,6⟩ ⟨1,2,6⟩ ⟨3,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_2_6 true) (c5_3_2_6 true)

private theorem c6_2_4_m2 (s : Bool) :
    flight 6 (basis s) ⟨2,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,4,-2⟩ ⟨1,4,-2⟩ ⟨3,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_m2 false) (c5_3_4_m2 false)
  | true => exact explicitParents 5 true ⟨2,4,-2⟩ ⟨1,4,-2⟩ ⟨3,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_m2 true) (c5_3_4_m2 true)

private theorem c6_2_4_0 (s : Bool) :
    flight 6 (basis s) ⟨2,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,4,0⟩ ⟨1,4,0⟩ ⟨3,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_0 false) (c5_3_4_0 false)
  | true => exact explicitParents 5 true ⟨2,4,0⟩ ⟨1,4,0⟩ ⟨3,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_0 true) (c5_3_4_0 true)

private theorem c6_2_4_2 (s : Bool) :
    flight 6 (basis s) ⟨2,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,4,2⟩ ⟨1,4,2⟩ ⟨3,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_2 false) (c5_3_4_2 false)
  | true => exact explicitParents 5 true ⟨2,4,2⟩ ⟨1,4,2⟩ ⟨3,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_2 true) (c5_3_4_2 true)

private theorem c6_2_4_4 (s : Bool) :
    flight 6 (basis s) ⟨2,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,4,4⟩ ⟨1,4,4⟩ ⟨3,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_4 false) (c5_3_4_4 false)
  | true => exact explicitParents 5 true ⟨2,4,4⟩ ⟨1,4,4⟩ ⟨3,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_4 true) (c5_3_4_4 true)

private theorem c6_2_4_6 (s : Bool) :
    flight 6 (basis s) ⟨2,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨2,4,6⟩ ⟨1,4,6⟩ ⟨3,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_6 false) (c5_3_4_6 false)
  | true => exact explicitParents 5 true ⟨2,4,6⟩ ⟨1,4,6⟩ ⟨3,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_1_4_6 true) (c5_3_4_6 true)

private theorem c6_4_m4_m2 (s : Bool) :
    flight 6 (basis s) ⟨4,-4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-4,-2⟩ ⟨3,-4,-2⟩ ⟨5,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_m2 false) (c5_5_m4_m2 false)
  | true => exact explicitParents 5 true ⟨4,-4,-2⟩ ⟨3,-4,-2⟩ ⟨5,-4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_m2 true) (c5_5_m4_m2 true)

private theorem c6_4_m4_0 (s : Bool) :
    flight 6 (basis s) ⟨4,-4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-4,0⟩ ⟨3,-4,0⟩ ⟨5,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_0 false) (c5_5_m4_0 false)
  | true => exact explicitParents 5 true ⟨4,-4,0⟩ ⟨3,-4,0⟩ ⟨5,-4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_0 true) (c5_5_m4_0 true)

private theorem c6_4_m4_2 (s : Bool) :
    flight 6 (basis s) ⟨4,-4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-4,2⟩ ⟨3,-4,2⟩ ⟨5,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_2 false) (c5_5_m4_2 false)
  | true => exact explicitParents 5 true ⟨4,-4,2⟩ ⟨3,-4,2⟩ ⟨5,-4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_2 true) (c5_5_m4_2 true)

private theorem c6_4_m4_4 (s : Bool) :
    flight 6 (basis s) ⟨4,-4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-4,4⟩ ⟨3,-4,4⟩ ⟨5,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_4 false) (c5_5_m4_4 false)
  | true => exact explicitParents 5 true ⟨4,-4,4⟩ ⟨3,-4,4⟩ ⟨5,-4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_4 true) (c5_5_m4_4 true)

private theorem c6_4_m4_6 (s : Bool) :
    flight 6 (basis s) ⟨4,-4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-4,6⟩ ⟨3,-4,6⟩ ⟨5,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_6 false) (c5_5_m4_6 false)
  | true => exact explicitParents 5 true ⟨4,-4,6⟩ ⟨3,-4,6⟩ ⟨5,-4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m4_6 true) (c5_5_m4_6 true)

private theorem c6_4_m2_m2 (s : Bool) :
    flight 6 (basis s) ⟨4,-2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-2,-2⟩ ⟨3,-2,-2⟩ ⟨5,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_m2 false) (c5_5_m2_m2 false)
  | true => exact explicitParents 5 true ⟨4,-2,-2⟩ ⟨3,-2,-2⟩ ⟨5,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_m2 true) (c5_5_m2_m2 true)

private theorem c6_4_m2_0 (s : Bool) :
    flight 6 (basis s) ⟨4,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-2,0⟩ ⟨3,-2,0⟩ ⟨5,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_0 false) (c5_5_m2_0 false)
  | true => exact explicitParents 5 true ⟨4,-2,0⟩ ⟨3,-2,0⟩ ⟨5,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_0 true) (c5_5_m2_0 true)

private theorem c6_4_m2_2 (s : Bool) :
    flight 6 (basis s) ⟨4,-2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-2,2⟩ ⟨3,-2,2⟩ ⟨5,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_2 false) (c5_5_m2_2 false)
  | true => exact explicitParents 5 true ⟨4,-2,2⟩ ⟨3,-2,2⟩ ⟨5,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_2 true) (c5_5_m2_2 true)

private theorem c6_4_m2_4 (s : Bool) :
    flight 6 (basis s) ⟨4,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-2,4⟩ ⟨3,-2,4⟩ ⟨5,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_4 false) (c5_5_m2_4 false)
  | true => exact explicitParents 5 true ⟨4,-2,4⟩ ⟨3,-2,4⟩ ⟨5,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_4 true) (c5_5_m2_4 true)

private theorem c6_4_m2_6 (s : Bool) :
    flight 6 (basis s) ⟨4,-2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,-2,6⟩ ⟨3,-2,6⟩ ⟨5,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_6 false) (c5_5_m2_6 false)
  | true => exact explicitParents 5 true ⟨4,-2,6⟩ ⟨3,-2,6⟩ ⟨5,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_m2_6 true) (c5_5_m2_6 true)

private theorem c6_4_0_m2 (s : Bool) :
    flight 6 (basis s) ⟨4,0,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,0,-2⟩ ⟨3,0,-2⟩ ⟨5,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_m2 false) (c5_5_0_m2 false)
  | true => exact explicitParents 5 true ⟨4,0,-2⟩ ⟨3,0,-2⟩ ⟨5,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_m2 true) (c5_5_0_m2 true)

private theorem c6_4_0_0 (s : Bool) :
    flight 6 (basis s) ⟨4,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,0,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_0 false) (c5_5_0_0 false)
  | true => exact explicitParents 5 true ⟨4,0,0⟩ ⟨3,0,0⟩ ⟨5,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_0 true) (c5_5_0_0 true)

private theorem c6_4_0_2 (s : Bool) :
    flight 6 (basis s) ⟨4,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,0,2⟩ ⟨3,0,2⟩ ⟨5,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_2 false) (c5_5_0_2 false)
  | true => exact explicitParents 5 true ⟨4,0,2⟩ ⟨3,0,2⟩ ⟨5,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_2 true) (c5_5_0_2 true)

private theorem c6_4_0_4 (s : Bool) :
    flight 6 (basis s) ⟨4,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,0,4⟩ ⟨3,0,4⟩ ⟨5,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_4 false) (c5_5_0_4 false)
  | true => exact explicitParents 5 true ⟨4,0,4⟩ ⟨3,0,4⟩ ⟨5,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_4 true) (c5_5_0_4 true)

private theorem c6_4_0_6 (s : Bool) :
    flight 6 (basis s) ⟨4,0,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,0,6⟩ ⟨3,0,6⟩ ⟨5,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_6 false) (c5_5_0_6 false)
  | true => exact explicitParents 5 true ⟨4,0,6⟩ ⟨3,0,6⟩ ⟨5,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_0_6 true) (c5_5_0_6 true)

private theorem c6_4_2_m2 (s : Bool) :
    flight 6 (basis s) ⟨4,2,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,2,-2⟩ ⟨3,2,-2⟩ ⟨5,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_m2 false) (c5_5_2_m2 false)
  | true => exact explicitParents 5 true ⟨4,2,-2⟩ ⟨3,2,-2⟩ ⟨5,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_m2 true) (c5_5_2_m2 true)

private theorem c6_4_2_0 (s : Bool) :
    flight 6 (basis s) ⟨4,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,2,0⟩ ⟨3,2,0⟩ ⟨5,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_0 false) (c5_5_2_0 false)
  | true => exact explicitParents 5 true ⟨4,2,0⟩ ⟨3,2,0⟩ ⟨5,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_0 true) (c5_5_2_0 true)

private theorem c6_4_2_2 (s : Bool) :
    flight 6 (basis s) ⟨4,2,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,2,2⟩ ⟨3,2,2⟩ ⟨5,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_2 false) (c5_5_2_2 false)
  | true => exact explicitParents 5 true ⟨4,2,2⟩ ⟨3,2,2⟩ ⟨5,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_2 true) (c5_5_2_2 true)

private theorem c6_4_2_4 (s : Bool) :
    flight 6 (basis s) ⟨4,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,2,4⟩ ⟨3,2,4⟩ ⟨5,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_4 false) (c5_5_2_4 false)
  | true => exact explicitParents 5 true ⟨4,2,4⟩ ⟨3,2,4⟩ ⟨5,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_4 true) (c5_5_2_4 true)

private theorem c6_4_2_6 (s : Bool) :
    flight 6 (basis s) ⟨4,2,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,2,6⟩ ⟨3,2,6⟩ ⟨5,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_6 false) (c5_5_2_6 false)
  | true => exact explicitParents 5 true ⟨4,2,6⟩ ⟨3,2,6⟩ ⟨5,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_2_6 true) (c5_5_2_6 true)

private theorem c6_4_4_m2 (s : Bool) :
    flight 6 (basis s) ⟨4,4,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,4,-2⟩ ⟨3,4,-2⟩ ⟨5,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_m2 false) (c5_5_4_m2 false)
  | true => exact explicitParents 5 true ⟨4,4,-2⟩ ⟨3,4,-2⟩ ⟨5,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_m2 true) (c5_5_4_m2 true)

private theorem c6_4_4_0 (s : Bool) :
    flight 6 (basis s) ⟨4,4,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,4,0⟩ ⟨3,4,0⟩ ⟨5,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_0 false) (c5_5_4_0 false)
  | true => exact explicitParents 5 true ⟨4,4,0⟩ ⟨3,4,0⟩ ⟨5,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_0 true) (c5_5_4_0 true)

private theorem c6_4_4_2 (s : Bool) :
    flight 6 (basis s) ⟨4,4,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,4,2⟩ ⟨3,4,2⟩ ⟨5,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_2 false) (c5_5_4_2 false)
  | true => exact explicitParents 5 true ⟨4,4,2⟩ ⟨3,4,2⟩ ⟨5,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_2 true) (c5_5_4_2 true)

private theorem c6_4_4_4 (s : Bool) :
    flight 6 (basis s) ⟨4,4,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,4,4⟩ ⟨3,4,4⟩ ⟨5,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_4 false) (c5_5_4_4 false)
  | true => exact explicitParents 5 true ⟨4,4,4⟩ ⟨3,4,4⟩ ⟨5,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_4 true) (c5_5_4_4 true)

private theorem c6_4_4_6 (s : Bool) :
    flight 6 (basis s) ⟨4,4,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 5 false ⟨4,4,6⟩ ⟨3,4,6⟩ ⟨5,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_6 false) (c5_5_4_6 false)
  | true => exact explicitParents 5 true ⟨4,4,6⟩ ⟨3,4,6⟩ ⟨5,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c5_3_4_6 true) (c5_5_4_6 true)

private theorem c7_m4_m3_m2 (s : Bool) :
    flight 7 (basis s) ⟨-4,-3,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-3,-2⟩ ⟨-4,-4,-2⟩ ⟨-4,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_m2 false) (c6_m4_m2_m2 false)
  | true => exact explicitParents 6 true ⟨-4,-3,-2⟩ ⟨-4,-4,-2⟩ ⟨-4,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_m2 true) (c6_m4_m2_m2 true)

private theorem c7_m4_m3_0 (s : Bool) :
    flight 7 (basis s) ⟨-4,-3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-3,0⟩ ⟨-4,-4,0⟩ ⟨-4,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_0 false) (c6_m4_m2_0 false)
  | true => exact explicitParents 6 true ⟨-4,-3,0⟩ ⟨-4,-4,0⟩ ⟨-4,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_0 true) (c6_m4_m2_0 true)

private theorem c7_m4_m3_2 (s : Bool) :
    flight 7 (basis s) ⟨-4,-3,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-3,2⟩ ⟨-4,-4,2⟩ ⟨-4,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_2 false) (c6_m4_m2_2 false)
  | true => exact explicitParents 6 true ⟨-4,-3,2⟩ ⟨-4,-4,2⟩ ⟨-4,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_2 true) (c6_m4_m2_2 true)

private theorem c7_m4_m3_4 (s : Bool) :
    flight 7 (basis s) ⟨-4,-3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-3,4⟩ ⟨-4,-4,4⟩ ⟨-4,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_4 false) (c6_m4_m2_4 false)
  | true => exact explicitParents 6 true ⟨-4,-3,4⟩ ⟨-4,-4,4⟩ ⟨-4,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_4 true) (c6_m4_m2_4 true)

private theorem c7_m4_m3_6 (s : Bool) :
    flight 7 (basis s) ⟨-4,-3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-3,6⟩ ⟨-4,-4,6⟩ ⟨-4,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_6 false) (c6_m4_m2_6 false)
  | true => exact explicitParents 6 true ⟨-4,-3,6⟩ ⟨-4,-4,6⟩ ⟨-4,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m4_6 true) (c6_m4_m2_6 true)

private theorem c7_m4_m1_m2 (s : Bool) :
    flight 7 (basis s) ⟨-4,-1,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-1,-2⟩ ⟨-4,-2,-2⟩ ⟨-4,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_m2 false) (c6_m4_0_m2 false)
  | true => exact explicitParents 6 true ⟨-4,-1,-2⟩ ⟨-4,-2,-2⟩ ⟨-4,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_m2 true) (c6_m4_0_m2 true)

private theorem c7_m4_m1_0 (s : Bool) :
    flight 7 (basis s) ⟨-4,-1,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-1,0⟩ ⟨-4,-2,0⟩ ⟨-4,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_0 false) (c6_m4_0_0 false)
  | true => exact explicitParents 6 true ⟨-4,-1,0⟩ ⟨-4,-2,0⟩ ⟨-4,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_0 true) (c6_m4_0_0 true)

private theorem c7_m4_m1_2 (s : Bool) :
    flight 7 (basis s) ⟨-4,-1,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-1,2⟩ ⟨-4,-2,2⟩ ⟨-4,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_2 false) (c6_m4_0_2 false)
  | true => exact explicitParents 6 true ⟨-4,-1,2⟩ ⟨-4,-2,2⟩ ⟨-4,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_2 true) (c6_m4_0_2 true)

private theorem c7_m4_m1_4 (s : Bool) :
    flight 7 (basis s) ⟨-4,-1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-1,4⟩ ⟨-4,-2,4⟩ ⟨-4,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_4 false) (c6_m4_0_4 false)
  | true => exact explicitParents 6 true ⟨-4,-1,4⟩ ⟨-4,-2,4⟩ ⟨-4,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_4 true) (c6_m4_0_4 true)

private theorem c7_m4_m1_6 (s : Bool) :
    flight 7 (basis s) ⟨-4,-1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,-1,6⟩ ⟨-4,-2,6⟩ ⟨-4,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_6 false) (c6_m4_0_6 false)
  | true => exact explicitParents 6 true ⟨-4,-1,6⟩ ⟨-4,-2,6⟩ ⟨-4,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_m2_6 true) (c6_m4_0_6 true)

private theorem c7_m4_1_m2 (s : Bool) :
    flight 7 (basis s) ⟨-4,1,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,1,-2⟩ ⟨-4,0,-2⟩ ⟨-4,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_m2 false) (c6_m4_2_m2 false)
  | true => exact explicitParents 6 true ⟨-4,1,-2⟩ ⟨-4,0,-2⟩ ⟨-4,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_m2 true) (c6_m4_2_m2 true)

private theorem c7_m4_1_0 (s : Bool) :
    flight 7 (basis s) ⟨-4,1,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,1,0⟩ ⟨-4,0,0⟩ ⟨-4,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_0 false) (c6_m4_2_0 false)
  | true => exact explicitParents 6 true ⟨-4,1,0⟩ ⟨-4,0,0⟩ ⟨-4,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_0 true) (c6_m4_2_0 true)

private theorem c7_m4_1_2 (s : Bool) :
    flight 7 (basis s) ⟨-4,1,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,1,2⟩ ⟨-4,0,2⟩ ⟨-4,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_2 false) (c6_m4_2_2 false)
  | true => exact explicitParents 6 true ⟨-4,1,2⟩ ⟨-4,0,2⟩ ⟨-4,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_2 true) (c6_m4_2_2 true)

private theorem c7_m4_1_4 (s : Bool) :
    flight 7 (basis s) ⟨-4,1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,1,4⟩ ⟨-4,0,4⟩ ⟨-4,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_4 false) (c6_m4_2_4 false)
  | true => exact explicitParents 6 true ⟨-4,1,4⟩ ⟨-4,0,4⟩ ⟨-4,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_4 true) (c6_m4_2_4 true)

private theorem c7_m4_1_6 (s : Bool) :
    flight 7 (basis s) ⟨-4,1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,1,6⟩ ⟨-4,0,6⟩ ⟨-4,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_6 false) (c6_m4_2_6 false)
  | true => exact explicitParents 6 true ⟨-4,1,6⟩ ⟨-4,0,6⟩ ⟨-4,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_0_6 true) (c6_m4_2_6 true)

private theorem c7_m4_3_m2 (s : Bool) :
    flight 7 (basis s) ⟨-4,3,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,3,-2⟩ ⟨-4,2,-2⟩ ⟨-4,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_m2 false) (c6_m4_4_m2 false)
  | true => exact explicitParents 6 true ⟨-4,3,-2⟩ ⟨-4,2,-2⟩ ⟨-4,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_m2 true) (c6_m4_4_m2 true)

private theorem c7_m4_3_0 (s : Bool) :
    flight 7 (basis s) ⟨-4,3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,3,0⟩ ⟨-4,2,0⟩ ⟨-4,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_0 false) (c6_m4_4_0 false)
  | true => exact explicitParents 6 true ⟨-4,3,0⟩ ⟨-4,2,0⟩ ⟨-4,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_0 true) (c6_m4_4_0 true)

private theorem c7_m4_3_2 (s : Bool) :
    flight 7 (basis s) ⟨-4,3,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,3,2⟩ ⟨-4,2,2⟩ ⟨-4,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_2 false) (c6_m4_4_2 false)
  | true => exact explicitParents 6 true ⟨-4,3,2⟩ ⟨-4,2,2⟩ ⟨-4,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_2 true) (c6_m4_4_2 true)

private theorem c7_m4_3_4 (s : Bool) :
    flight 7 (basis s) ⟨-4,3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,3,4⟩ ⟨-4,2,4⟩ ⟨-4,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_4 false) (c6_m4_4_4 false)
  | true => exact explicitParents 6 true ⟨-4,3,4⟩ ⟨-4,2,4⟩ ⟨-4,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_4 true) (c6_m4_4_4 true)

private theorem c7_m4_3_6 (s : Bool) :
    flight 7 (basis s) ⟨-4,3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-4,3,6⟩ ⟨-4,2,6⟩ ⟨-4,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_6 false) (c6_m4_4_6 false)
  | true => exact explicitParents 6 true ⟨-4,3,6⟩ ⟨-4,2,6⟩ ⟨-4,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m4_2_6 true) (c6_m4_4_6 true)

private theorem c7_m2_m3_m2 (s : Bool) :
    flight 7 (basis s) ⟨-2,-3,-2⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨0,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,-1,0⟩ rfl rfl (c6_m2_m4_m2 false) (c6_m2_m2_m2 false)
  | true => exact explicitParents 6 true ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c6_m2_m4_m2 true) (c6_m2_m2_m2 true)

private theorem c7_m2_m3_0 (s : Bool) :
    flight 7 (basis s) ⟨-2,-3,0⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-3,0⟩ ⟨-2,-4,0⟩ ⟨-2,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩ rfl rfl (c6_m2_m4_0 false) (c6_m2_m2_0 false)
  | true => exact explicitParents 6 true ⟨-2,-3,0⟩ ⟨-2,-4,0⟩ ⟨-2,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,-2,0⟩ rfl rfl (c6_m2_m4_0 true) (c6_m2_m2_0 true)

private theorem c7_m2_m3_2 (s : Bool) :
    flight 7 (basis s) ⟨-2,-3,2⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-3,2⟩ ⟨-2,-4,2⟩ ⟨-2,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩ rfl rfl (c6_m2_m4_2 false) (c6_m2_m2_2 false)
  | true => exact explicitParents 6 true ⟨-2,-3,2⟩ ⟨-2,-4,2⟩ ⟨-2,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩ rfl rfl (c6_m2_m4_2 true) (c6_m2_m2_2 true)

private theorem c7_m2_m3_4 (s : Bool) :
    flight 7 (basis s) ⟨-2,-3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-3,4⟩ ⟨-2,-4,4⟩ ⟨-2,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m4_4 false) (c6_m2_m2_4 false)
  | true => exact explicitParents 6 true ⟨-2,-3,4⟩ ⟨-2,-4,4⟩ ⟨-2,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m4_4 true) (c6_m2_m2_4 true)

private theorem c7_m2_m3_6 (s : Bool) :
    flight 7 (basis s) ⟨-2,-3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-3,6⟩ ⟨-2,-4,6⟩ ⟨-2,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m4_6 false) (c6_m2_m2_6 false)
  | true => exact explicitParents 6 true ⟨-2,-3,6⟩ ⟨-2,-4,6⟩ ⟨-2,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m4_6 true) (c6_m2_m2_6 true)

private theorem c7_m2_m1_m2 (s : Bool) :
    flight 7 (basis s) ⟨-2,-1,-2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,-1,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-1,-2⟩ ⟨-2,-2,-2⟩ ⟨-2,0,-2⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c6_m2_m2_m2 false) (c6_m2_0_m2 false)
  | true => exact explicitParents 6 true ⟨-2,-1,-2⟩ ⟨-2,-2,-2⟩ ⟨-2,0,-2⟩ ⟨0,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_m2 true) (c6_m2_0_m2 true)

private theorem c7_m2_m1_0 (s : Bool) :
    flight 7 (basis s) ⟨-2,-1,0⟩ = (if s then ⟨0,-2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩ ⟨0,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_0 false) (c6_m2_0_0 false)
  | true => exact explicitParents 6 true ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩ ⟨0,0,-2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_0 true) (c6_m2_0_0 true)

private theorem c7_m2_m1_2 (s : Bool) :
    flight 7 (basis s) ⟨-2,-1,2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,1,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-1,2⟩ ⟨-2,-2,2⟩ ⟨-2,0,2⟩ ⟨0,0,1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c6_m2_m2_2 false) (c6_m2_0_2 false)
  | true => exact explicitParents 6 true ⟨-2,-1,2⟩ ⟨-2,-2,2⟩ ⟨-2,0,2⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_2 true) (c6_m2_0_2 true)

private theorem c7_m2_m1_4 (s : Bool) :
    flight 7 (basis s) ⟨-2,-1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-1,4⟩ ⟨-2,-2,4⟩ ⟨-2,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_4 false) (c6_m2_0_4 false)
  | true => exact explicitParents 6 true ⟨-2,-1,4⟩ ⟨-2,-2,4⟩ ⟨-2,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_4 true) (c6_m2_0_4 true)

private theorem c7_m2_m1_6 (s : Bool) :
    flight 7 (basis s) ⟨-2,-1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,-1,6⟩ ⟨-2,-2,6⟩ ⟨-2,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_6 false) (c6_m2_0_6 false)
  | true => exact explicitParents 6 true ⟨-2,-1,6⟩ ⟨-2,-2,6⟩ ⟨-2,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_m2_6 true) (c6_m2_0_6 true)

private theorem c7_m2_1_m2 (s : Bool) :
    flight 7 (basis s) ⟨-2,1,-2⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨-2,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,1,-2⟩ ⟨-2,0,-2⟩ ⟨-2,2,-2⟩ ⟨0,0,0,2⟩ ⟨0,0,1,0⟩ rfl rfl (c6_m2_0_m2 false) (c6_m2_2_m2 false)
  | true => exact explicitParents 6 true ⟨-2,1,-2⟩ ⟨-2,0,-2⟩ ⟨-2,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c6_m2_0_m2 true) (c6_m2_2_m2 true)

private theorem c7_m2_1_0 (s : Bool) :
    flight 7 (basis s) ⟨-2,1,0⟩ = (if s then ⟨0,0,0,-2⟩ else ⟨0,0,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,1,0⟩ ⟨-2,0,0⟩ ⟨-2,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩ rfl rfl (c6_m2_0_0 false) (c6_m2_2_0 false)
  | true => exact explicitParents 6 true ⟨-2,1,0⟩ ⟨-2,0,0⟩ ⟨-2,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,2,0⟩ rfl rfl (c6_m2_0_0 true) (c6_m2_2_0 true)

private theorem c7_m2_1_2 (s : Bool) :
    flight 7 (basis s) ⟨-2,1,2⟩ = (if s then ⟨0,0,1,0⟩ else ⟨-2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,1,2⟩ ⟨-2,0,2⟩ ⟨-2,2,2⟩ ⟨0,0,0,2⟩ ⟨0,0,-1,0⟩ rfl rfl (c6_m2_0_2 false) (c6_m2_2_2 false)
  | true => exact explicitParents 6 true ⟨-2,1,2⟩ ⟨-2,0,2⟩ ⟨-2,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩ rfl rfl (c6_m2_0_2 true) (c6_m2_2_2 true)

private theorem c7_m2_1_4 (s : Bool) :
    flight 7 (basis s) ⟨-2,1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,1,4⟩ ⟨-2,0,4⟩ ⟨-2,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_0_4 false) (c6_m2_2_4 false)
  | true => exact explicitParents 6 true ⟨-2,1,4⟩ ⟨-2,0,4⟩ ⟨-2,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_0_4 true) (c6_m2_2_4 true)

private theorem c7_m2_1_6 (s : Bool) :
    flight 7 (basis s) ⟨-2,1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,1,6⟩ ⟨-2,0,6⟩ ⟨-2,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_0_6 false) (c6_m2_2_6 false)
  | true => exact explicitParents 6 true ⟨-2,1,6⟩ ⟨-2,0,6⟩ ⟨-2,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_0_6 true) (c6_m2_2_6 true)

private theorem c7_m2_3_m2 (s : Bool) :
    flight 7 (basis s) ⟨-2,3,-2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,3,-2⟩ ⟨-2,2,-2⟩ ⟨-2,4,-2⟩ ⟨0,0,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_m2 false) (c6_m2_4_m2 false)
  | true => exact explicitParents 6 true ⟨-2,3,-2⟩ ⟨-2,2,-2⟩ ⟨-2,4,-2⟩ ⟨0,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_m2 true) (c6_m2_4_m2 true)

private theorem c7_m2_3_0 (s : Bool) :
    flight 7 (basis s) ⟨-2,3,0⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,3,0⟩ ⟨-2,2,0⟩ ⟨-2,4,0⟩ ⟨0,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_0 false) (c6_m2_4_0 false)
  | true => exact explicitParents 6 true ⟨-2,3,0⟩ ⟨-2,2,0⟩ ⟨-2,4,0⟩ ⟨0,0,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_0 true) (c6_m2_4_0 true)

private theorem c7_m2_3_2 (s : Bool) :
    flight 7 (basis s) ⟨-2,3,2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,3,2⟩ ⟨-2,2,2⟩ ⟨-2,4,2⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_2 false) (c6_m2_4_2 false)
  | true => exact explicitParents 6 true ⟨-2,3,2⟩ ⟨-2,2,2⟩ ⟨-2,4,2⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_2 true) (c6_m2_4_2 true)

private theorem c7_m2_3_4 (s : Bool) :
    flight 7 (basis s) ⟨-2,3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,3,4⟩ ⟨-2,2,4⟩ ⟨-2,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_4 false) (c6_m2_4_4 false)
  | true => exact explicitParents 6 true ⟨-2,3,4⟩ ⟨-2,2,4⟩ ⟨-2,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_4 true) (c6_m2_4_4 true)

private theorem c7_m2_3_6 (s : Bool) :
    flight 7 (basis s) ⟨-2,3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨-2,3,6⟩ ⟨-2,2,6⟩ ⟨-2,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_6 false) (c6_m2_4_6 false)
  | true => exact explicitParents 6 true ⟨-2,3,6⟩ ⟨-2,2,6⟩ ⟨-2,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_m2_2_6 true) (c6_m2_4_6 true)

private theorem c7_0_m3_m2 (s : Bool) :
    flight 7 (basis s) ⟨0,-3,-2⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,0,0⟩ ⟨1,0,0,1⟩ rfl rfl (c6_0_m4_m2 false) (c6_0_m2_m2 false)
  | true => exact explicitParents 6 true ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,1,-1,0⟩ rfl rfl (c6_0_m4_m2 true) (c6_0_m2_m2 true)

private theorem c7_0_m3_0 (s : Bool) :
    flight 7 (basis s) ⟨0,-3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-3,0⟩ ⟨0,-4,0⟩ ⟨0,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_0 false) (c6_0_m2_0 false)
  | true => exact explicitParents 6 true ⟨0,-3,0⟩ ⟨0,-4,0⟩ ⟨0,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_0 true) (c6_0_m2_0 true)

private theorem c7_0_m3_2 (s : Bool) :
    flight 7 (basis s) ⟨0,-3,2⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-3,2⟩ ⟨0,-4,2⟩ ⟨0,-2,2⟩ ⟨0,0,0,0⟩ ⟨1,0,0,1⟩ rfl rfl (c6_0_m4_2 false) (c6_0_m2_2 false)
  | true => exact explicitParents 6 true ⟨0,-3,2⟩ ⟨0,-4,2⟩ ⟨0,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,1,-1,0⟩ rfl rfl (c6_0_m4_2 true) (c6_0_m2_2 true)

private theorem c7_0_m3_4 (s : Bool) :
    flight 7 (basis s) ⟨0,-3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-3,4⟩ ⟨0,-4,4⟩ ⟨0,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_4 false) (c6_0_m2_4 false)
  | true => exact explicitParents 6 true ⟨0,-3,4⟩ ⟨0,-4,4⟩ ⟨0,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_4 true) (c6_0_m2_4 true)

private theorem c7_0_m3_6 (s : Bool) :
    flight 7 (basis s) ⟨0,-3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-3,6⟩ ⟨0,-4,6⟩ ⟨0,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_6 false) (c6_0_m2_6 false)
  | true => exact explicitParents 6 true ⟨0,-3,6⟩ ⟨0,-4,6⟩ ⟨0,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m4_6 true) (c6_0_m2_6 true)

private theorem c7_0_m1_m2 (s : Bool) :
    flight 7 (basis s) ⟨0,-1,-2⟩ = (if s then ⟨0,0,-2,0⟩ else ⟨0,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-1,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,-2⟩ ⟨1,0,0,1⟩ ⟨0,-2,0,0⟩ rfl rfl (c6_0_m2_m2 false) (c6_0_0_m2 false)
  | true => exact explicitParents 6 true ⟨0,-1,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,-2⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,-2⟩ rfl rfl (c6_0_m2_m2 true) (c6_0_0_m2 true)

private theorem c7_0_m1_0 (s : Bool) :
    flight 7 (basis s) ⟨0,-1,0⟩ = (if s then ⟨0,0,0,-4⟩ else ⟨0,0,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,-4⟩ rfl rfl (c6_0_m2_0 false) (c6_0_0_0 false)
  | true => exact explicitParents 6 true ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-4,0,0⟩ rfl rfl (c6_0_m2_0 true) (c6_0_0_0 true)

private theorem c7_0_m1_2 (s : Bool) :
    flight 7 (basis s) ⟨0,-1,2⟩ = (if s then ⟨0,0,2,0⟩ else ⟨0,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-1,2⟩ ⟨0,-2,2⟩ ⟨0,0,2⟩ ⟨1,0,0,1⟩ ⟨0,2,0,0⟩ rfl rfl (c6_0_m2_2 false) (c6_0_0_2 false)
  | true => exact explicitParents 6 true ⟨0,-1,2⟩ ⟨0,-2,2⟩ ⟨0,0,2⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c6_0_m2_2 true) (c6_0_0_2 true)

private theorem c7_0_m1_4 (s : Bool) :
    flight 7 (basis s) ⟨0,-1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-1,4⟩ ⟨0,-2,4⟩ ⟨0,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m2_4 false) (c6_0_0_4 false)
  | true => exact explicitParents 6 true ⟨0,-1,4⟩ ⟨0,-2,4⟩ ⟨0,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m2_4 true) (c6_0_0_4 true)

private theorem c7_0_m1_6 (s : Bool) :
    flight 7 (basis s) ⟨0,-1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,-1,6⟩ ⟨0,-2,6⟩ ⟨0,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m2_6 false) (c6_0_0_6 false)
  | true => exact explicitParents 6 true ⟨0,-1,6⟩ ⟨0,-2,6⟩ ⟨0,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_m2_6 true) (c6_0_0_6 true)

private theorem c7_0_1_m2 (s : Bool) :
    flight 7 (basis s) ⟨0,1,-2⟩ = (if s then ⟨2,0,0,0⟩ else ⟨0,-2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,1,-2⟩ ⟨0,0,-2⟩ ⟨0,2,-2⟩ ⟨0,-2,0,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c6_0_0_m2 false) (c6_0_2_m2 false)
  | true => exact explicitParents 6 true ⟨0,1,-2⟩ ⟨0,0,-2⟩ ⟨0,2,-2⟩ ⟨0,0,0,-2⟩ ⟨0,1,1,0⟩ rfl rfl (c6_0_0_m2 true) (c6_0_2_m2 true)

private theorem c7_0_1_0 (s : Bool) :
    flight 7 (basis s) ⟨0,1,0⟩ = (if s then ⟨0,-4,0,0⟩ else ⟨4,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩ ⟨0,0,0,-4⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_0 false) (c6_0_2_0 false)
  | true => exact explicitParents 6 true ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩ ⟨0,-4,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_0 true) (c6_0_2_0 true)

private theorem c7_0_1_2 (s : Bool) :
    flight 7 (basis s) ⟨0,1,2⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,1,2⟩ ⟨0,0,2⟩ ⟨0,2,2⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c6_0_0_2 false) (c6_0_2_2 false)
  | true => exact explicitParents 6 true ⟨0,1,2⟩ ⟨0,0,2⟩ ⟨0,2,2⟩ ⟨0,0,0,2⟩ ⟨0,1,1,0⟩ rfl rfl (c6_0_0_2 true) (c6_0_2_2 true)

private theorem c7_0_1_4 (s : Bool) :
    flight 7 (basis s) ⟨0,1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,1,4⟩ ⟨0,0,4⟩ ⟨0,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_4 false) (c6_0_2_4 false)
  | true => exact explicitParents 6 true ⟨0,1,4⟩ ⟨0,0,4⟩ ⟨0,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_4 true) (c6_0_2_4 true)

private theorem c7_0_1_6 (s : Bool) :
    flight 7 (basis s) ⟨0,1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,1,6⟩ ⟨0,0,6⟩ ⟨0,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_6 false) (c6_0_2_6 false)
  | true => exact explicitParents 6 true ⟨0,1,6⟩ ⟨0,0,6⟩ ⟨0,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_0_6 true) (c6_0_2_6 true)

private theorem c7_0_3_m2 (s : Bool) :
    flight 7 (basis s) ⟨0,3,-2⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,3,-2⟩ ⟨0,2,-2⟩ ⟨0,4,-2⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_m2 false) (c6_0_4_m2 false)
  | true => exact explicitParents 6 true ⟨0,3,-2⟩ ⟨0,2,-2⟩ ⟨0,4,-2⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_m2 true) (c6_0_4_m2 true)

private theorem c7_0_3_0 (s : Bool) :
    flight 7 (basis s) ⟨0,3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_0 false) (c6_0_4_0 false)
  | true => exact explicitParents 6 true ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_0 true) (c6_0_4_0 true)

private theorem c7_0_3_2 (s : Bool) :
    flight 7 (basis s) ⟨0,3,2⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,3,2⟩ ⟨0,2,2⟩ ⟨0,4,2⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_2 false) (c6_0_4_2 false)
  | true => exact explicitParents 6 true ⟨0,3,2⟩ ⟨0,2,2⟩ ⟨0,4,2⟩ ⟨0,1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_2 true) (c6_0_4_2 true)

private theorem c7_0_3_4 (s : Bool) :
    flight 7 (basis s) ⟨0,3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,3,4⟩ ⟨0,2,4⟩ ⟨0,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_4 false) (c6_0_4_4 false)
  | true => exact explicitParents 6 true ⟨0,3,4⟩ ⟨0,2,4⟩ ⟨0,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_4 true) (c6_0_4_4 true)

private theorem c7_0_3_6 (s : Bool) :
    flight 7 (basis s) ⟨0,3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨0,3,6⟩ ⟨0,2,6⟩ ⟨0,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_6 false) (c6_0_4_6 false)
  | true => exact explicitParents 6 true ⟨0,3,6⟩ ⟨0,2,6⟩ ⟨0,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_0_2_6 true) (c6_0_4_6 true)

private theorem c7_2_m3_m2 (s : Bool) :
    flight 7 (basis s) ⟨2,-3,-2⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c6_2_m4_m2 false) (c6_2_m2_m2 false)
  | true => exact explicitParents 6 true ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c6_2_m4_m2 true) (c6_2_m2_m2 true)

private theorem c7_2_m3_0 (s : Bool) :
    flight 7 (basis s) ⟨2,-3,0⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-3,0⟩ ⟨2,-4,0⟩ ⟨2,-2,0⟩ ⟨0,0,0,0⟩ ⟨2,0,0,0⟩ rfl rfl (c6_2_m4_0 false) (c6_2_m2_0 false)
  | true => exact explicitParents 6 true ⟨2,-3,0⟩ ⟨2,-4,0⟩ ⟨2,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c6_2_m4_0 true) (c6_2_m2_0 true)

private theorem c7_2_m3_2 (s : Bool) :
    flight 7 (basis s) ⟨2,-3,2⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨0,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-3,2⟩ ⟨2,-4,2⟩ ⟨2,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c6_2_m4_2 false) (c6_2_m2_2 false)
  | true => exact explicitParents 6 true ⟨2,-3,2⟩ ⟨2,-4,2⟩ ⟨2,-2,2⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c6_2_m4_2 true) (c6_2_m2_2 true)

private theorem c7_2_m3_4 (s : Bool) :
    flight 7 (basis s) ⟨2,-3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-3,4⟩ ⟨2,-4,4⟩ ⟨2,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m4_4 false) (c6_2_m2_4 false)
  | true => exact explicitParents 6 true ⟨2,-3,4⟩ ⟨2,-4,4⟩ ⟨2,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m4_4 true) (c6_2_m2_4 true)

private theorem c7_2_m3_6 (s : Bool) :
    flight 7 (basis s) ⟨2,-3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-3,6⟩ ⟨2,-4,6⟩ ⟨2,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m4_6 false) (c6_2_m2_6 false)
  | true => exact explicitParents 6 true ⟨2,-3,6⟩ ⟨2,-4,6⟩ ⟨2,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m4_6 true) (c6_2_m2_6 true)

private theorem c7_2_m1_m2 (s : Bool) :
    flight 7 (basis s) ⟨2,-1,-2⟩ = (if s then ⟨1,0,0,2⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-1,-2⟩ ⟨2,-2,-2⟩ ⟨2,0,-2⟩ ⟨0,-1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_m2 false) (c6_2_0_m2 false)
  | true => exact explicitParents 6 true ⟨2,-1,-2⟩ ⟨2,-2,-2⟩ ⟨2,0,-2⟩ ⟨1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c6_2_m2_m2 true) (c6_2_0_m2 true)

private theorem c7_2_m1_0 (s : Bool) :
    flight 7 (basis s) ⟨2,-1,0⟩ = (if s then ⟨0,2,0,0⟩ else ⟨2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩ ⟨2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_0 false) (c6_2_0_0 false)
  | true => exact explicitParents 6 true ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_0 true) (c6_2_0_0 true)

private theorem c7_2_m1_2 (s : Bool) :
    flight 7 (basis s) ⟨2,-1,2⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-1,2⟩ ⟨2,-2,2⟩ ⟨2,0,2⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_2 false) (c6_2_0_2 false)
  | true => exact explicitParents 6 true ⟨2,-1,2⟩ ⟨2,-2,2⟩ ⟨2,0,2⟩ ⟨-1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c6_2_m2_2 true) (c6_2_0_2 true)

private theorem c7_2_m1_4 (s : Bool) :
    flight 7 (basis s) ⟨2,-1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-1,4⟩ ⟨2,-2,4⟩ ⟨2,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_4 false) (c6_2_0_4 false)
  | true => exact explicitParents 6 true ⟨2,-1,4⟩ ⟨2,-2,4⟩ ⟨2,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_4 true) (c6_2_0_4 true)

private theorem c7_2_m1_6 (s : Bool) :
    flight 7 (basis s) ⟨2,-1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,-1,6⟩ ⟨2,-2,6⟩ ⟨2,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_6 false) (c6_2_0_6 false)
  | true => exact explicitParents 6 true ⟨2,-1,6⟩ ⟨2,-2,6⟩ ⟨2,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_m2_6 true) (c6_2_0_6 true)

private theorem c7_2_1_m2 (s : Bool) :
    flight 7 (basis s) ⟨2,1,-2⟩ = (if s then ⟨0,2,-1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,1,-2⟩ ⟨2,0,-2⟩ ⟨2,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c6_2_0_m2 false) (c6_2_2_m2 false)
  | true => exact explicitParents 6 true ⟨2,1,-2⟩ ⟨2,0,-2⟩ ⟨2,2,-2⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c6_2_0_m2 true) (c6_2_2_m2 true)

private theorem c7_2_1_0 (s : Bool) :
    flight 7 (basis s) ⟨2,1,0⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,1,0⟩ ⟨2,0,0⟩ ⟨2,2,0⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c6_2_0_0 false) (c6_2_2_0 false)
  | true => exact explicitParents 6 true ⟨2,1,0⟩ ⟨2,0,0⟩ ⟨2,2,0⟩ ⟨0,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c6_2_0_0 true) (c6_2_2_0 true)

private theorem c7_2_1_2 (s : Bool) :
    flight 7 (basis s) ⟨2,1,2⟩ = (if s then ⟨0,2,1,0⟩ else ⟨0,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,1,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c6_2_0_2 false) (c6_2_2_2 false)
  | true => exact explicitParents 6 true ⟨2,1,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ ⟨0,2,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c6_2_0_2 true) (c6_2_2_2 true)

private theorem c7_2_1_4 (s : Bool) :
    flight 7 (basis s) ⟨2,1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,1,4⟩ ⟨2,0,4⟩ ⟨2,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_0_4 false) (c6_2_2_4 false)
  | true => exact explicitParents 6 true ⟨2,1,4⟩ ⟨2,0,4⟩ ⟨2,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_0_4 true) (c6_2_2_4 true)

private theorem c7_2_1_6 (s : Bool) :
    flight 7 (basis s) ⟨2,1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,1,6⟩ ⟨2,0,6⟩ ⟨2,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_0_6 false) (c6_2_2_6 false)
  | true => exact explicitParents 6 true ⟨2,1,6⟩ ⟨2,0,6⟩ ⟨2,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_0_6 true) (c6_2_2_6 true)

private theorem c7_2_3_m2 (s : Bool) :
    flight 7 (basis s) ⟨2,3,-2⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,3,-2⟩ ⟨2,2,-2⟩ ⟨2,4,-2⟩ ⟨0,-1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_m2 false) (c6_2_4_m2 false)
  | true => exact explicitParents 6 true ⟨2,3,-2⟩ ⟨2,2,-2⟩ ⟨2,4,-2⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_m2 true) (c6_2_4_m2 true)

private theorem c7_2_3_0 (s : Bool) :
    flight 7 (basis s) ⟨2,3,0⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,3,0⟩ ⟨2,2,0⟩ ⟨2,4,0⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_0 false) (c6_2_4_0 false)
  | true => exact explicitParents 6 true ⟨2,3,0⟩ ⟨2,2,0⟩ ⟨2,4,0⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_0 true) (c6_2_4_0 true)

private theorem c7_2_3_2 (s : Bool) :
    flight 7 (basis s) ⟨2,3,2⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,3,2⟩ ⟨2,2,2⟩ ⟨2,4,2⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_2 false) (c6_2_4_2 false)
  | true => exact explicitParents 6 true ⟨2,3,2⟩ ⟨2,2,2⟩ ⟨2,4,2⟩ ⟨1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_2 true) (c6_2_4_2 true)

private theorem c7_2_3_4 (s : Bool) :
    flight 7 (basis s) ⟨2,3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,3,4⟩ ⟨2,2,4⟩ ⟨2,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_4 false) (c6_2_4_4 false)
  | true => exact explicitParents 6 true ⟨2,3,4⟩ ⟨2,2,4⟩ ⟨2,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_4 true) (c6_2_4_4 true)

private theorem c7_2_3_6 (s : Bool) :
    flight 7 (basis s) ⟨2,3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨2,3,6⟩ ⟨2,2,6⟩ ⟨2,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_6 false) (c6_2_4_6 false)
  | true => exact explicitParents 6 true ⟨2,3,6⟩ ⟨2,2,6⟩ ⟨2,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_2_2_6 true) (c6_2_4_6 true)

private theorem c7_4_m3_m2 (s : Bool) :
    flight 7 (basis s) ⟨4,-3,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-3,-2⟩ ⟨4,-4,-2⟩ ⟨4,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_m2 false) (c6_4_m2_m2 false)
  | true => exact explicitParents 6 true ⟨4,-3,-2⟩ ⟨4,-4,-2⟩ ⟨4,-2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_m2 true) (c6_4_m2_m2 true)

private theorem c7_4_m3_0 (s : Bool) :
    flight 7 (basis s) ⟨4,-3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-3,0⟩ ⟨4,-4,0⟩ ⟨4,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_0 false) (c6_4_m2_0 false)
  | true => exact explicitParents 6 true ⟨4,-3,0⟩ ⟨4,-4,0⟩ ⟨4,-2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_0 true) (c6_4_m2_0 true)

private theorem c7_4_m3_2 (s : Bool) :
    flight 7 (basis s) ⟨4,-3,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-3,2⟩ ⟨4,-4,2⟩ ⟨4,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_2 false) (c6_4_m2_2 false)
  | true => exact explicitParents 6 true ⟨4,-3,2⟩ ⟨4,-4,2⟩ ⟨4,-2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_2 true) (c6_4_m2_2 true)

private theorem c7_4_m3_4 (s : Bool) :
    flight 7 (basis s) ⟨4,-3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-3,4⟩ ⟨4,-4,4⟩ ⟨4,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_4 false) (c6_4_m2_4 false)
  | true => exact explicitParents 6 true ⟨4,-3,4⟩ ⟨4,-4,4⟩ ⟨4,-2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_4 true) (c6_4_m2_4 true)

private theorem c7_4_m3_6 (s : Bool) :
    flight 7 (basis s) ⟨4,-3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-3,6⟩ ⟨4,-4,6⟩ ⟨4,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_6 false) (c6_4_m2_6 false)
  | true => exact explicitParents 6 true ⟨4,-3,6⟩ ⟨4,-4,6⟩ ⟨4,-2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m4_6 true) (c6_4_m2_6 true)

private theorem c7_4_m1_m2 (s : Bool) :
    flight 7 (basis s) ⟨4,-1,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-1,-2⟩ ⟨4,-2,-2⟩ ⟨4,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_m2 false) (c6_4_0_m2 false)
  | true => exact explicitParents 6 true ⟨4,-1,-2⟩ ⟨4,-2,-2⟩ ⟨4,0,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_m2 true) (c6_4_0_m2 true)

private theorem c7_4_m1_0 (s : Bool) :
    flight 7 (basis s) ⟨4,-1,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-1,0⟩ ⟨4,-2,0⟩ ⟨4,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_0 false) (c6_4_0_0 false)
  | true => exact explicitParents 6 true ⟨4,-1,0⟩ ⟨4,-2,0⟩ ⟨4,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_0 true) (c6_4_0_0 true)

private theorem c7_4_m1_2 (s : Bool) :
    flight 7 (basis s) ⟨4,-1,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-1,2⟩ ⟨4,-2,2⟩ ⟨4,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_2 false) (c6_4_0_2 false)
  | true => exact explicitParents 6 true ⟨4,-1,2⟩ ⟨4,-2,2⟩ ⟨4,0,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_2 true) (c6_4_0_2 true)

private theorem c7_4_m1_4 (s : Bool) :
    flight 7 (basis s) ⟨4,-1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-1,4⟩ ⟨4,-2,4⟩ ⟨4,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_4 false) (c6_4_0_4 false)
  | true => exact explicitParents 6 true ⟨4,-1,4⟩ ⟨4,-2,4⟩ ⟨4,0,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_4 true) (c6_4_0_4 true)

private theorem c7_4_m1_6 (s : Bool) :
    flight 7 (basis s) ⟨4,-1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,-1,6⟩ ⟨4,-2,6⟩ ⟨4,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_6 false) (c6_4_0_6 false)
  | true => exact explicitParents 6 true ⟨4,-1,6⟩ ⟨4,-2,6⟩ ⟨4,0,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_m2_6 true) (c6_4_0_6 true)

private theorem c7_4_1_m2 (s : Bool) :
    flight 7 (basis s) ⟨4,1,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,1,-2⟩ ⟨4,0,-2⟩ ⟨4,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_m2 false) (c6_4_2_m2 false)
  | true => exact explicitParents 6 true ⟨4,1,-2⟩ ⟨4,0,-2⟩ ⟨4,2,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_m2 true) (c6_4_2_m2 true)

private theorem c7_4_1_0 (s : Bool) :
    flight 7 (basis s) ⟨4,1,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,1,0⟩ ⟨4,0,0⟩ ⟨4,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_0 false) (c6_4_2_0 false)
  | true => exact explicitParents 6 true ⟨4,1,0⟩ ⟨4,0,0⟩ ⟨4,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_0 true) (c6_4_2_0 true)

private theorem c7_4_1_2 (s : Bool) :
    flight 7 (basis s) ⟨4,1,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,1,2⟩ ⟨4,0,2⟩ ⟨4,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_2 false) (c6_4_2_2 false)
  | true => exact explicitParents 6 true ⟨4,1,2⟩ ⟨4,0,2⟩ ⟨4,2,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_2 true) (c6_4_2_2 true)

private theorem c7_4_1_4 (s : Bool) :
    flight 7 (basis s) ⟨4,1,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,1,4⟩ ⟨4,0,4⟩ ⟨4,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_4 false) (c6_4_2_4 false)
  | true => exact explicitParents 6 true ⟨4,1,4⟩ ⟨4,0,4⟩ ⟨4,2,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_4 true) (c6_4_2_4 true)

private theorem c7_4_1_6 (s : Bool) :
    flight 7 (basis s) ⟨4,1,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,1,6⟩ ⟨4,0,6⟩ ⟨4,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_6 false) (c6_4_2_6 false)
  | true => exact explicitParents 6 true ⟨4,1,6⟩ ⟨4,0,6⟩ ⟨4,2,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_0_6 true) (c6_4_2_6 true)

private theorem c7_4_3_m2 (s : Bool) :
    flight 7 (basis s) ⟨4,3,-2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,3,-2⟩ ⟨4,2,-2⟩ ⟨4,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_m2 false) (c6_4_4_m2 false)
  | true => exact explicitParents 6 true ⟨4,3,-2⟩ ⟨4,2,-2⟩ ⟨4,4,-2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_m2 true) (c6_4_4_m2 true)

private theorem c7_4_3_0 (s : Bool) :
    flight 7 (basis s) ⟨4,3,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,3,0⟩ ⟨4,2,0⟩ ⟨4,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_0 false) (c6_4_4_0 false)
  | true => exact explicitParents 6 true ⟨4,3,0⟩ ⟨4,2,0⟩ ⟨4,4,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_0 true) (c6_4_4_0 true)

private theorem c7_4_3_2 (s : Bool) :
    flight 7 (basis s) ⟨4,3,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,3,2⟩ ⟨4,2,2⟩ ⟨4,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_2 false) (c6_4_4_2 false)
  | true => exact explicitParents 6 true ⟨4,3,2⟩ ⟨4,2,2⟩ ⟨4,4,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_2 true) (c6_4_4_2 true)

private theorem c7_4_3_4 (s : Bool) :
    flight 7 (basis s) ⟨4,3,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,3,4⟩ ⟨4,2,4⟩ ⟨4,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_4 false) (c6_4_4_4 false)
  | true => exact explicitParents 6 true ⟨4,3,4⟩ ⟨4,2,4⟩ ⟨4,4,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_4 true) (c6_4_4_4 true)

private theorem c7_4_3_6 (s : Bool) :
    flight 7 (basis s) ⟨4,3,6⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 6 false ⟨4,3,6⟩ ⟨4,2,6⟩ ⟨4,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_6 false) (c6_4_4_6 false)
  | true => exact explicitParents 6 true ⟨4,3,6⟩ ⟨4,2,6⟩ ⟨4,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c6_4_2_6 true) (c6_4_4_6 true)

private theorem c8_m4_m3_m1 (s : Bool) :
    flight 8 (basis s) ⟨-4,-3,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-3,-1⟩ ⟨-4,-3,-2⟩ ⟨-4,-3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_m2 false) (c7_m4_m3_0 false)
  | true => exact explicitParents 7 true ⟨-4,-3,-1⟩ ⟨-4,-3,-2⟩ ⟨-4,-3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_m2 true) (c7_m4_m3_0 true)

private theorem c8_m4_m3_1 (s : Bool) :
    flight 8 (basis s) ⟨-4,-3,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-3,1⟩ ⟨-4,-3,0⟩ ⟨-4,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_0 false) (c7_m4_m3_2 false)
  | true => exact explicitParents 7 true ⟨-4,-3,1⟩ ⟨-4,-3,0⟩ ⟨-4,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_0 true) (c7_m4_m3_2 true)

private theorem c8_m4_m3_3 (s : Bool) :
    flight 8 (basis s) ⟨-4,-3,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-3,3⟩ ⟨-4,-3,2⟩ ⟨-4,-3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_2 false) (c7_m4_m3_4 false)
  | true => exact explicitParents 7 true ⟨-4,-3,3⟩ ⟨-4,-3,2⟩ ⟨-4,-3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_2 true) (c7_m4_m3_4 true)

private theorem c8_m4_m3_5 (s : Bool) :
    flight 8 (basis s) ⟨-4,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-3,5⟩ ⟨-4,-3,4⟩ ⟨-4,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_4 false) (c7_m4_m3_6 false)
  | true => exact explicitParents 7 true ⟨-4,-3,5⟩ ⟨-4,-3,4⟩ ⟨-4,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m3_4 true) (c7_m4_m3_6 true)

private theorem c8_m4_m1_m1 (s : Bool) :
    flight 8 (basis s) ⟨-4,-1,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-1,-1⟩ ⟨-4,-1,-2⟩ ⟨-4,-1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_m2 false) (c7_m4_m1_0 false)
  | true => exact explicitParents 7 true ⟨-4,-1,-1⟩ ⟨-4,-1,-2⟩ ⟨-4,-1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_m2 true) (c7_m4_m1_0 true)

private theorem c8_m4_m1_1 (s : Bool) :
    flight 8 (basis s) ⟨-4,-1,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-1,1⟩ ⟨-4,-1,0⟩ ⟨-4,-1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_0 false) (c7_m4_m1_2 false)
  | true => exact explicitParents 7 true ⟨-4,-1,1⟩ ⟨-4,-1,0⟩ ⟨-4,-1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_0 true) (c7_m4_m1_2 true)

private theorem c8_m4_m1_3 (s : Bool) :
    flight 8 (basis s) ⟨-4,-1,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-1,3⟩ ⟨-4,-1,2⟩ ⟨-4,-1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_2 false) (c7_m4_m1_4 false)
  | true => exact explicitParents 7 true ⟨-4,-1,3⟩ ⟨-4,-1,2⟩ ⟨-4,-1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_2 true) (c7_m4_m1_4 true)

private theorem c8_m4_m1_5 (s : Bool) :
    flight 8 (basis s) ⟨-4,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,-1,5⟩ ⟨-4,-1,4⟩ ⟨-4,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_4 false) (c7_m4_m1_6 false)
  | true => exact explicitParents 7 true ⟨-4,-1,5⟩ ⟨-4,-1,4⟩ ⟨-4,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_m1_4 true) (c7_m4_m1_6 true)

private theorem c8_m4_1_m1 (s : Bool) :
    flight 8 (basis s) ⟨-4,1,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,1,-1⟩ ⟨-4,1,-2⟩ ⟨-4,1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_m2 false) (c7_m4_1_0 false)
  | true => exact explicitParents 7 true ⟨-4,1,-1⟩ ⟨-4,1,-2⟩ ⟨-4,1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_m2 true) (c7_m4_1_0 true)

private theorem c8_m4_1_1 (s : Bool) :
    flight 8 (basis s) ⟨-4,1,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,1,1⟩ ⟨-4,1,0⟩ ⟨-4,1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_0 false) (c7_m4_1_2 false)
  | true => exact explicitParents 7 true ⟨-4,1,1⟩ ⟨-4,1,0⟩ ⟨-4,1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_0 true) (c7_m4_1_2 true)

private theorem c8_m4_1_3 (s : Bool) :
    flight 8 (basis s) ⟨-4,1,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,1,3⟩ ⟨-4,1,2⟩ ⟨-4,1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_2 false) (c7_m4_1_4 false)
  | true => exact explicitParents 7 true ⟨-4,1,3⟩ ⟨-4,1,2⟩ ⟨-4,1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_2 true) (c7_m4_1_4 true)

private theorem c8_m4_1_5 (s : Bool) :
    flight 8 (basis s) ⟨-4,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,1,5⟩ ⟨-4,1,4⟩ ⟨-4,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_4 false) (c7_m4_1_6 false)
  | true => exact explicitParents 7 true ⟨-4,1,5⟩ ⟨-4,1,4⟩ ⟨-4,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_1_4 true) (c7_m4_1_6 true)

private theorem c8_m4_3_m1 (s : Bool) :
    flight 8 (basis s) ⟨-4,3,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,3,-1⟩ ⟨-4,3,-2⟩ ⟨-4,3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_m2 false) (c7_m4_3_0 false)
  | true => exact explicitParents 7 true ⟨-4,3,-1⟩ ⟨-4,3,-2⟩ ⟨-4,3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_m2 true) (c7_m4_3_0 true)

private theorem c8_m4_3_1 (s : Bool) :
    flight 8 (basis s) ⟨-4,3,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,3,1⟩ ⟨-4,3,0⟩ ⟨-4,3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_0 false) (c7_m4_3_2 false)
  | true => exact explicitParents 7 true ⟨-4,3,1⟩ ⟨-4,3,0⟩ ⟨-4,3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_0 true) (c7_m4_3_2 true)

private theorem c8_m4_3_3 (s : Bool) :
    flight 8 (basis s) ⟨-4,3,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,3,3⟩ ⟨-4,3,2⟩ ⟨-4,3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_2 false) (c7_m4_3_4 false)
  | true => exact explicitParents 7 true ⟨-4,3,3⟩ ⟨-4,3,2⟩ ⟨-4,3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_2 true) (c7_m4_3_4 true)

private theorem c8_m4_3_5 (s : Bool) :
    flight 8 (basis s) ⟨-4,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-4,3,5⟩ ⟨-4,3,4⟩ ⟨-4,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_4 false) (c7_m4_3_6 false)
  | true => exact explicitParents 7 true ⟨-4,3,5⟩ ⟨-4,3,4⟩ ⟨-4,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m4_3_4 true) (c7_m4_3_6 true)

private theorem c8_m2_m3_m1 (s : Bool) :
    flight 8 (basis s) ⟨-2,-3,-1⟩ = (if s then ⟨0,-1,2,0⟩ else ⟨-1,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-3,-1⟩ ⟨-2,-3,-2⟩ ⟨-2,-3,0⟩ ⟨0,0,0,1⟩ ⟨0,0,2,0⟩ rfl rfl (c7_m2_m3_m2 false) (c7_m2_m3_0 false)
  | true => exact explicitParents 7 true ⟨-2,-3,-1⟩ ⟨-2,-3,-2⟩ ⟨-2,-3,0⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c7_m2_m3_m2 true) (c7_m2_m3_0 true)

private theorem c8_m2_m3_1 (s : Bool) :
    flight 8 (basis s) ⟨-2,-3,1⟩ = (if s then ⟨-2,0,0,-1⟩ else ⟨0,2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-3,1⟩ ⟨-2,-3,0⟩ ⟨-2,-3,2⟩ ⟨0,0,2,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c7_m2_m3_0 false) (c7_m2_m3_2 false)
  | true => exact explicitParents 7 true ⟨-2,-3,1⟩ ⟨-2,-3,0⟩ ⟨-2,-3,2⟩ ⟨0,0,0,2⟩ ⟨0,0,1,0⟩ rfl rfl (c7_m2_m3_0 true) (c7_m2_m3_2 true)

private theorem c8_m2_m3_3 (s : Bool) :
    flight 8 (basis s) ⟨-2,-3,3⟩ = (if s then ⟨0,1,0,0⟩ else ⟨1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-3,3⟩ ⟨-2,-3,2⟩ ⟨-2,-3,4⟩ ⟨0,0,0,-1⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m3_2 false) (c7_m2_m3_4 false)
  | true => exact explicitParents 7 true ⟨-2,-3,3⟩ ⟨-2,-3,2⟩ ⟨-2,-3,4⟩ ⟨0,0,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m3_2 true) (c7_m2_m3_4 true)

private theorem c8_m2_m3_5 (s : Bool) :
    flight 8 (basis s) ⟨-2,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-3,5⟩ ⟨-2,-3,4⟩ ⟨-2,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m3_4 false) (c7_m2_m3_6 false)
  | true => exact explicitParents 7 true ⟨-2,-3,5⟩ ⟨-2,-3,4⟩ ⟨-2,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m3_4 true) (c7_m2_m3_6 true)

private theorem c8_m2_m1_m1 (s : Bool) :
    flight 8 (basis s) ⟨-2,-1,-1⟩ = (if s then ⟨1,0,0,-2⟩ else ⟨0,1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-1,-1⟩ ⟨-2,-1,-2⟩ ⟨-2,-1,0⟩ ⟨0,-1,2,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c7_m2_m1_m2 false) (c7_m2_m1_0 false)
  | true => exact explicitParents 7 true ⟨-2,-1,-1⟩ ⟨-2,-1,-2⟩ ⟨-2,-1,0⟩ ⟨1,0,0,0⟩ ⟨0,-2,0,0⟩ rfl rfl (c7_m2_m1_m2 true) (c7_m2_m1_0 true)

private theorem c8_m2_m1_1 (s : Bool) :
    flight 8 (basis s) ⟨-2,-1,1⟩ = (if s then ⟨0,-2,-1,0⟩ else ⟨-2,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-1,1⟩ ⟨-2,-1,0⟩ ⟨-2,-1,2⟩ ⟨-2,0,0,0⟩ ⟨0,1,2,0⟩ rfl rfl (c7_m2_m1_0 false) (c7_m2_m1_2 false)
  | true => exact explicitParents 7 true ⟨-2,-1,1⟩ ⟨-2,-1,0⟩ ⟨-2,-1,2⟩ ⟨0,-2,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c7_m2_m1_0 true) (c7_m2_m1_2 true)

private theorem c8_m2_m1_3 (s : Bool) :
    flight 8 (basis s) ⟨-2,-1,3⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,3,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-1,3⟩ ⟨-2,-1,2⟩ ⟨-2,-1,4⟩ ⟨0,1,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m1_2 false) (c7_m2_m1_4 false)
  | true => exact explicitParents 7 true ⟨-2,-1,3⟩ ⟨-2,-1,2⟩ ⟨-2,-1,4⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m1_2 true) (c7_m2_m1_4 true)

private theorem c8_m2_m1_5 (s : Bool) :
    flight 8 (basis s) ⟨-2,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,-1,5⟩ ⟨-2,-1,4⟩ ⟨-2,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m1_4 false) (c7_m2_m1_6 false)
  | true => exact explicitParents 7 true ⟨-2,-1,5⟩ ⟨-2,-1,4⟩ ⟨-2,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_m1_4 true) (c7_m2_m1_6 true)

private theorem c8_m2_1_m1 (s : Bool) :
    flight 8 (basis s) ⟨-2,1,-1⟩ = (if s then ⟨0,-1,-2,0⟩ else ⟨-1,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,1,-1⟩ ⟨-2,1,-2⟩ ⟨-2,1,0⟩ ⟨-2,0,0,-1⟩ ⟨0,0,2,0⟩ rfl rfl (c7_m2_1_m2 false) (c7_m2_1_0 false)
  | true => exact explicitParents 7 true ⟨-2,1,-1⟩ ⟨-2,1,-2⟩ ⟨-2,1,0⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,-2⟩ rfl rfl (c7_m2_1_m2 true) (c7_m2_1_0 true)

private theorem c8_m2_1_1 (s : Bool) :
    flight 8 (basis s) ⟨-2,1,1⟩ = (if s then ⟨2,0,0,-1⟩ else ⟨0,2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,1,1⟩ ⟨-2,1,0⟩ ⟨-2,1,2⟩ ⟨0,0,2,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c7_m2_1_0 false) (c7_m2_1_2 false)
  | true => exact explicitParents 7 true ⟨-2,1,1⟩ ⟨-2,1,0⟩ ⟨-2,1,2⟩ ⟨0,0,0,-2⟩ ⟨0,0,1,0⟩ rfl rfl (c7_m2_1_0 true) (c7_m2_1_2 true)

private theorem c8_m2_1_3 (s : Bool) :
    flight 8 (basis s) ⟨-2,1,3⟩ = (if s then ⟨0,1,0,0⟩ else ⟨-3,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,1,3⟩ ⟨-2,1,2⟩ ⟨-2,1,4⟩ ⟨-2,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_1_2 false) (c7_m2_1_4 false)
  | true => exact explicitParents 7 true ⟨-2,1,3⟩ ⟨-2,1,2⟩ ⟨-2,1,4⟩ ⟨0,0,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_1_2 true) (c7_m2_1_4 true)

private theorem c8_m2_1_5 (s : Bool) :
    flight 8 (basis s) ⟨-2,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,1,5⟩ ⟨-2,1,4⟩ ⟨-2,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_1_4 false) (c7_m2_1_6 false)
  | true => exact explicitParents 7 true ⟨-2,1,5⟩ ⟨-2,1,4⟩ ⟨-2,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_1_4 true) (c7_m2_1_6 true)

private theorem c8_m2_3_m1 (s : Bool) :
    flight 8 (basis s) ⟨-2,3,-1⟩ = (if s then ⟨1,0,0,2⟩ else ⟨0,1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,3,-1⟩ ⟨-2,3,-2⟩ ⟨-2,3,0⟩ ⟨0,1,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c7_m2_3_m2 false) (c7_m2_3_0 false)
  | true => exact explicitParents 7 true ⟨-2,3,-1⟩ ⟨-2,3,-2⟩ ⟨-2,3,0⟩ ⟨1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c7_m2_3_m2 true) (c7_m2_3_0 true)

private theorem c8_m2_3_1 (s : Bool) :
    flight 8 (basis s) ⟨-2,3,1⟩ = (if s then ⟨0,2,-1,0⟩ else ⟨-2,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,3,1⟩ ⟨-2,3,0⟩ ⟨-2,3,2⟩ ⟨-2,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c7_m2_3_0 false) (c7_m2_3_2 false)
  | true => exact explicitParents 7 true ⟨-2,3,1⟩ ⟨-2,3,0⟩ ⟨-2,3,2⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c7_m2_3_0 true) (c7_m2_3_2 true)

private theorem c8_m2_3_3 (s : Bool) :
    flight 8 (basis s) ⟨-2,3,3⟩ = (if s then ⟨-1,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,3,3⟩ ⟨-2,3,2⟩ ⟨-2,3,4⟩ ⟨0,-1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_3_2 false) (c7_m2_3_4 false)
  | true => exact explicitParents 7 true ⟨-2,3,3⟩ ⟨-2,3,2⟩ ⟨-2,3,4⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_3_2 true) (c7_m2_3_4 true)

private theorem c8_m2_3_5 (s : Bool) :
    flight 8 (basis s) ⟨-2,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨-2,3,5⟩ ⟨-2,3,4⟩ ⟨-2,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_3_4 false) (c7_m2_3_6 false)
  | true => exact explicitParents 7 true ⟨-2,3,5⟩ ⟨-2,3,4⟩ ⟨-2,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_m2_3_4 true) (c7_m2_3_6 true)

private theorem c8_0_m3_m1 (s : Bool) :
    flight 8 (basis s) ⟨0,-3,-1⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-3,-1⟩ ⟨0,-3,-2⟩ ⟨0,-3,0⟩ ⟨0,0,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_m2 false) (c7_0_m3_0 false)
  | true => exact explicitParents 7 true ⟨0,-3,-1⟩ ⟨0,-3,-2⟩ ⟨0,-3,0⟩ ⟨0,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_m2 true) (c7_0_m3_0 true)

private theorem c8_0_m3_1 (s : Bool) :
    flight 8 (basis s) ⟨0,-3,1⟩ = (if s then ⟨0,0,2,0⟩ else ⟨0,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-3,1⟩ ⟨0,-3,0⟩ ⟨0,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,2,0⟩ rfl rfl (c7_0_m3_0 false) (c7_0_m3_2 false)
  | true => exact explicitParents 7 true ⟨0,-3,1⟩ ⟨0,-3,0⟩ ⟨0,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩ rfl rfl (c7_0_m3_0 true) (c7_0_m3_2 true)

private theorem c8_0_m3_3 (s : Bool) :
    flight 8 (basis s) ⟨0,-3,3⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-3,3⟩ ⟨0,-3,2⟩ ⟨0,-3,4⟩ ⟨0,0,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_2 false) (c7_0_m3_4 false)
  | true => exact explicitParents 7 true ⟨0,-3,3⟩ ⟨0,-3,2⟩ ⟨0,-3,4⟩ ⟨0,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_2 true) (c7_0_m3_4 true)

private theorem c8_0_m3_5 (s : Bool) :
    flight 8 (basis s) ⟨0,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-3,5⟩ ⟨0,-3,4⟩ ⟨0,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_4 false) (c7_0_m3_6 false)
  | true => exact explicitParents 7 true ⟨0,-3,5⟩ ⟨0,-3,4⟩ ⟨0,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m3_4 true) (c7_0_m3_6 true)

private theorem c8_0_m1_m1 (s : Bool) :
    flight 8 (basis s) ⟨0,-1,-1⟩ = (if s then ⟨0,-2,-4,0⟩ else ⟨2,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩ ⟨0,0,0,-2⟩ ⟨0,0,-4,0⟩ rfl rfl (c7_0_m1_m2 false) (c7_0_m1_0 false)
  | true => exact explicitParents 7 true ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩ ⟨0,0,-2,0⟩ ⟨0,0,0,-4⟩ rfl rfl (c7_0_m1_m2 true) (c7_0_m1_0 true)

private theorem c8_0_m1_1 (s : Bool) :
    flight 8 (basis s) ⟨0,-1,1⟩ = (if s then ⟨4,0,0,-2⟩ else ⟨0,-4,2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩ ⟨0,0,-4,0⟩ ⟨0,0,0,2⟩ rfl rfl (c7_0_m1_0 false) (c7_0_m1_2 false)
  | true => exact explicitParents 7 true ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩ ⟨0,0,0,-4⟩ ⟨0,0,2,0⟩ rfl rfl (c7_0_m1_0 true) (c7_0_m1_2 true)

private theorem c8_0_m1_3 (s : Bool) :
    flight 8 (basis s) ⟨0,-1,3⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-1,3⟩ ⟨0,-1,2⟩ ⟨0,-1,4⟩ ⟨0,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m1_2 false) (c7_0_m1_4 false)
  | true => exact explicitParents 7 true ⟨0,-1,3⟩ ⟨0,-1,2⟩ ⟨0,-1,4⟩ ⟨0,0,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m1_2 true) (c7_0_m1_4 true)

private theorem c8_0_m1_5 (s : Bool) :
    flight 8 (basis s) ⟨0,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,-1,5⟩ ⟨0,-1,4⟩ ⟨0,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m1_4 false) (c7_0_m1_6 false)
  | true => exact explicitParents 7 true ⟨0,-1,5⟩ ⟨0,-1,4⟩ ⟨0,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_m1_4 true) (c7_0_m1_6 true)

private theorem c8_0_1_m1 (s : Bool) :
    flight 8 (basis s) ⟨0,1,-1⟩ = (if s then ⟨2,0,0,-4⟩ else ⟨0,-2,4,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩ ⟨0,-2,0,0⟩ ⟨4,0,0,0⟩ rfl rfl (c7_0_1_m2 false) (c7_0_1_0 false)
  | true => exact explicitParents 7 true ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩ ⟨2,0,0,0⟩ ⟨0,-4,0,0⟩ rfl rfl (c7_0_1_m2 true) (c7_0_1_0 true)

private theorem c8_0_1_1 (s : Bool) :
    flight 8 (basis s) ⟨0,1,1⟩ = (if s then ⟨0,-4,-2,0⟩ else ⟨4,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩ ⟨4,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c7_0_1_0 false) (c7_0_1_2 false)
  | true => exact explicitParents 7 true ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩ ⟨0,-4,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c7_0_1_0 true) (c7_0_1_2 true)

private theorem c8_0_1_3 (s : Bool) :
    flight 8 (basis s) ⟨0,1,3⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,2,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,1,3⟩ ⟨0,1,2⟩ ⟨0,1,4⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_1_2 false) (c7_0_1_4 false)
  | true => exact explicitParents 7 true ⟨0,1,3⟩ ⟨0,1,2⟩ ⟨0,1,4⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_1_2 true) (c7_0_1_4 true)

private theorem c8_0_1_5 (s : Bool) :
    flight 8 (basis s) ⟨0,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,1,5⟩ ⟨0,1,4⟩ ⟨0,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_1_4 false) (c7_0_1_6 false)
  | true => exact explicitParents 7 true ⟨0,1,5⟩ ⟨0,1,4⟩ ⟨0,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_1_4 true) (c7_0_1_6 true)

private theorem c8_0_3_m1 (s : Bool) :
    flight 8 (basis s) ⟨0,3,-1⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,3,-1⟩ ⟨0,3,-2⟩ ⟨0,3,0⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_m2 false) (c7_0_3_0 false)
  | true => exact explicitParents 7 true ⟨0,3,-1⟩ ⟨0,3,-2⟩ ⟨0,3,0⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_m2 true) (c7_0_3_0 true)

private theorem c8_0_3_1 (s : Bool) :
    flight 8 (basis s) ⟨0,3,1⟩ = (if s then ⟨0,0,0,2⟩ else ⟨0,0,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,3,1⟩ ⟨0,3,0⟩ ⟨0,3,2⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c7_0_3_0 false) (c7_0_3_2 false)
  | true => exact explicitParents 7 true ⟨0,3,1⟩ ⟨0,3,0⟩ ⟨0,3,2⟩ ⟨0,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c7_0_3_0 true) (c7_0_3_2 true)

private theorem c8_0_3_3 (s : Bool) :
    flight 8 (basis s) ⟨0,3,3⟩ = (if s then ⟨0,2,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,3,3⟩ ⟨0,3,2⟩ ⟨0,3,4⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_2 false) (c7_0_3_4 false)
  | true => exact explicitParents 7 true ⟨0,3,3⟩ ⟨0,3,2⟩ ⟨0,3,4⟩ ⟨0,2,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_2 true) (c7_0_3_4 true)

private theorem c8_0_3_5 (s : Bool) :
    flight 8 (basis s) ⟨0,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨0,3,5⟩ ⟨0,3,4⟩ ⟨0,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_4 false) (c7_0_3_6 false)
  | true => exact explicitParents 7 true ⟨0,3,5⟩ ⟨0,3,4⟩ ⟨0,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_0_3_4 true) (c7_0_3_6 true)

private theorem c8_2_m3_m1 (s : Bool) :
    flight 8 (basis s) ⟨2,-3,-1⟩ = (if s then ⟨0,1,2,0⟩ else ⟨1,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-3,-1⟩ ⟨2,-3,-2⟩ ⟨2,-3,0⟩ ⟨0,0,0,-1⟩ ⟨0,0,2,0⟩ rfl rfl (c7_2_m3_m2 false) (c7_2_m3_0 false)
  | true => exact explicitParents 7 true ⟨2,-3,-1⟩ ⟨2,-3,-2⟩ ⟨2,-3,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c7_2_m3_m2 true) (c7_2_m3_0 true)

private theorem c8_2_m3_1 (s : Bool) :
    flight 8 (basis s) ⟨2,-3,1⟩ = (if s then ⟨-2,0,0,1⟩ else ⟨0,2,1,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-3,1⟩ ⟨2,-3,0⟩ ⟨2,-3,2⟩ ⟨0,0,2,0⟩ ⟨0,0,0,1⟩ rfl rfl (c7_2_m3_0 false) (c7_2_m3_2 false)
  | true => exact explicitParents 7 true ⟨2,-3,1⟩ ⟨2,-3,0⟩ ⟨2,-3,2⟩ ⟨0,0,0,2⟩ ⟨0,0,-1,0⟩ rfl rfl (c7_2_m3_0 true) (c7_2_m3_2 true)

private theorem c8_2_m3_3 (s : Bool) :
    flight 8 (basis s) ⟨2,-3,3⟩ = (if s then ⟨0,-1,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-3,3⟩ ⟨2,-3,2⟩ ⟨2,-3,4⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m3_2 false) (c7_2_m3_4 false)
  | true => exact explicitParents 7 true ⟨2,-3,3⟩ ⟨2,-3,2⟩ ⟨2,-3,4⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m3_2 true) (c7_2_m3_4 true)

private theorem c8_2_m3_5 (s : Bool) :
    flight 8 (basis s) ⟨2,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-3,5⟩ ⟨2,-3,4⟩ ⟨2,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m3_4 false) (c7_2_m3_6 false)
  | true => exact explicitParents 7 true ⟨2,-3,5⟩ ⟨2,-3,4⟩ ⟨2,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m3_4 true) (c7_2_m3_6 true)

private theorem c8_2_m1_m1 (s : Bool) :
    flight 8 (basis s) ⟨2,-1,-1⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,-1,2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-1,-1⟩ ⟨2,-1,-2⟩ ⟨2,-1,0⟩ ⟨0,-1,0,0⟩ ⟨2,0,0,0⟩ rfl rfl (c7_2_m1_m2 false) (c7_2_m1_0 false)
  | true => exact explicitParents 7 true ⟨2,-1,-1⟩ ⟨2,-1,-2⟩ ⟨2,-1,0⟩ ⟨1,0,0,2⟩ ⟨0,2,0,0⟩ rfl rfl (c7_2_m1_m2 true) (c7_2_m1_0 true)

private theorem c8_2_m1_1 (s : Bool) :
    flight 8 (basis s) ⟨2,-1,1⟩ = (if s then ⟨0,2,1,0⟩ else ⟨2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-1,1⟩ ⟨2,-1,0⟩ ⟨2,-1,2⟩ ⟨2,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c7_2_m1_0 false) (c7_2_m1_2 false)
  | true => exact explicitParents 7 true ⟨2,-1,1⟩ ⟨2,-1,0⟩ ⟨2,-1,2⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c7_2_m1_0 true) (c7_2_m1_2 true)

private theorem c8_2_m1_3 (s : Bool) :
    flight 8 (basis s) ⟨2,-1,3⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-1,3⟩ ⟨2,-1,2⟩ ⟨2,-1,4⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m1_2 false) (c7_2_m1_4 false)
  | true => exact explicitParents 7 true ⟨2,-1,3⟩ ⟨2,-1,2⟩ ⟨2,-1,4⟩ ⟨-1,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m1_2 true) (c7_2_m1_4 true)

private theorem c8_2_m1_5 (s : Bool) :
    flight 8 (basis s) ⟨2,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,-1,5⟩ ⟨2,-1,4⟩ ⟨2,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m1_4 false) (c7_2_m1_6 false)
  | true => exact explicitParents 7 true ⟨2,-1,5⟩ ⟨2,-1,4⟩ ⟨2,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_m1_4 true) (c7_2_m1_6 true)

private theorem c8_2_1_m1 (s : Bool) :
    flight 8 (basis s) ⟨2,1,-1⟩ = (if s then ⟨0,1,2,0⟩ else ⟨1,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,1,-1⟩ ⟨2,1,-2⟩ ⟨2,1,0⟩ ⟨0,0,0,-1⟩ ⟨0,0,-2,0⟩ rfl rfl (c7_2_1_m2 false) (c7_2_1_0 false)
  | true => exact explicitParents 7 true ⟨2,1,-1⟩ ⟨2,1,-2⟩ ⟨2,1,0⟩ ⟨0,2,-1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c7_2_1_m2 true) (c7_2_1_0 true)

private theorem c8_2_1_1 (s : Bool) :
    flight 8 (basis s) ⟨2,1,1⟩ = (if s then ⟨-2,0,0,1⟩ else ⟨0,-2,1,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,1,1⟩ ⟨2,1,0⟩ ⟨2,1,2⟩ ⟨0,0,-2,0⟩ ⟨0,0,0,1⟩ rfl rfl (c7_2_1_0 false) (c7_2_1_2 false)
  | true => exact explicitParents 7 true ⟨2,1,1⟩ ⟨2,1,0⟩ ⟨2,1,2⟩ ⟨0,0,0,2⟩ ⟨0,2,1,0⟩ rfl rfl (c7_2_1_0 true) (c7_2_1_2 true)

private theorem c8_2_1_3 (s : Bool) :
    flight 8 (basis s) ⟨2,1,3⟩ = (if s then ⟨0,3,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,1,3⟩ ⟨2,1,2⟩ ⟨2,1,4⟩ ⟨0,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_1_2 false) (c7_2_1_4 false)
  | true => exact explicitParents 7 true ⟨2,1,3⟩ ⟨2,1,2⟩ ⟨2,1,4⟩ ⟨0,2,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_1_2 true) (c7_2_1_4 true)

private theorem c8_2_1_5 (s : Bool) :
    flight 8 (basis s) ⟨2,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,1,5⟩ ⟨2,1,4⟩ ⟨2,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_1_4 false) (c7_2_1_6 false)
  | true => exact explicitParents 7 true ⟨2,1,5⟩ ⟨2,1,4⟩ ⟨2,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_1_4 true) (c7_2_1_6 true)

private theorem c8_2_3_m1 (s : Bool) :
    flight 8 (basis s) ⟨2,3,-1⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,-1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,3,-1⟩ ⟨2,3,-2⟩ ⟨2,3,0⟩ ⟨0,-1,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c7_2_3_m2 false) (c7_2_3_0 false)
  | true => exact explicitParents 7 true ⟨2,3,-1⟩ ⟨2,3,-2⟩ ⟨2,3,0⟩ ⟨-1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c7_2_3_m2 true) (c7_2_3_0 true)

private theorem c8_2_3_1 (s : Bool) :
    flight 8 (basis s) ⟨2,3,1⟩ = (if s then ⟨0,2,1,0⟩ else ⟨-2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,3,1⟩ ⟨2,3,0⟩ ⟨2,3,2⟩ ⟨-2,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c7_2_3_0 false) (c7_2_3_2 false)
  | true => exact explicitParents 7 true ⟨2,3,1⟩ ⟨2,3,0⟩ ⟨2,3,2⟩ ⟨0,2,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c7_2_3_0 true) (c7_2_3_2 true)

private theorem c8_2_3_3 (s : Bool) :
    flight 8 (basis s) ⟨2,3,3⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,3,3⟩ ⟨2,3,2⟩ ⟨2,3,4⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_3_2 false) (c7_2_3_4 false)
  | true => exact explicitParents 7 true ⟨2,3,3⟩ ⟨2,3,2⟩ ⟨2,3,4⟩ ⟨1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_3_2 true) (c7_2_3_4 true)

private theorem c8_2_3_5 (s : Bool) :
    flight 8 (basis s) ⟨2,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨2,3,5⟩ ⟨2,3,4⟩ ⟨2,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_3_4 false) (c7_2_3_6 false)
  | true => exact explicitParents 7 true ⟨2,3,5⟩ ⟨2,3,4⟩ ⟨2,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_2_3_4 true) (c7_2_3_6 true)

private theorem c8_4_m3_m1 (s : Bool) :
    flight 8 (basis s) ⟨4,-3,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-3,-1⟩ ⟨4,-3,-2⟩ ⟨4,-3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_m2 false) (c7_4_m3_0 false)
  | true => exact explicitParents 7 true ⟨4,-3,-1⟩ ⟨4,-3,-2⟩ ⟨4,-3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_m2 true) (c7_4_m3_0 true)

private theorem c8_4_m3_1 (s : Bool) :
    flight 8 (basis s) ⟨4,-3,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-3,1⟩ ⟨4,-3,0⟩ ⟨4,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_0 false) (c7_4_m3_2 false)
  | true => exact explicitParents 7 true ⟨4,-3,1⟩ ⟨4,-3,0⟩ ⟨4,-3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_0 true) (c7_4_m3_2 true)

private theorem c8_4_m3_3 (s : Bool) :
    flight 8 (basis s) ⟨4,-3,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-3,3⟩ ⟨4,-3,2⟩ ⟨4,-3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_2 false) (c7_4_m3_4 false)
  | true => exact explicitParents 7 true ⟨4,-3,3⟩ ⟨4,-3,2⟩ ⟨4,-3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_2 true) (c7_4_m3_4 true)

private theorem c8_4_m3_5 (s : Bool) :
    flight 8 (basis s) ⟨4,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-3,5⟩ ⟨4,-3,4⟩ ⟨4,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_4 false) (c7_4_m3_6 false)
  | true => exact explicitParents 7 true ⟨4,-3,5⟩ ⟨4,-3,4⟩ ⟨4,-3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m3_4 true) (c7_4_m3_6 true)

private theorem c8_4_m1_m1 (s : Bool) :
    flight 8 (basis s) ⟨4,-1,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-1,-1⟩ ⟨4,-1,-2⟩ ⟨4,-1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_m2 false) (c7_4_m1_0 false)
  | true => exact explicitParents 7 true ⟨4,-1,-1⟩ ⟨4,-1,-2⟩ ⟨4,-1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_m2 true) (c7_4_m1_0 true)

private theorem c8_4_m1_1 (s : Bool) :
    flight 8 (basis s) ⟨4,-1,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-1,1⟩ ⟨4,-1,0⟩ ⟨4,-1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_0 false) (c7_4_m1_2 false)
  | true => exact explicitParents 7 true ⟨4,-1,1⟩ ⟨4,-1,0⟩ ⟨4,-1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_0 true) (c7_4_m1_2 true)

private theorem c8_4_m1_3 (s : Bool) :
    flight 8 (basis s) ⟨4,-1,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-1,3⟩ ⟨4,-1,2⟩ ⟨4,-1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_2 false) (c7_4_m1_4 false)
  | true => exact explicitParents 7 true ⟨4,-1,3⟩ ⟨4,-1,2⟩ ⟨4,-1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_2 true) (c7_4_m1_4 true)

private theorem c8_4_m1_5 (s : Bool) :
    flight 8 (basis s) ⟨4,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,-1,5⟩ ⟨4,-1,4⟩ ⟨4,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_4 false) (c7_4_m1_6 false)
  | true => exact explicitParents 7 true ⟨4,-1,5⟩ ⟨4,-1,4⟩ ⟨4,-1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_m1_4 true) (c7_4_m1_6 true)

private theorem c8_4_1_m1 (s : Bool) :
    flight 8 (basis s) ⟨4,1,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,1,-1⟩ ⟨4,1,-2⟩ ⟨4,1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_m2 false) (c7_4_1_0 false)
  | true => exact explicitParents 7 true ⟨4,1,-1⟩ ⟨4,1,-2⟩ ⟨4,1,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_m2 true) (c7_4_1_0 true)

private theorem c8_4_1_1 (s : Bool) :
    flight 8 (basis s) ⟨4,1,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,1,1⟩ ⟨4,1,0⟩ ⟨4,1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_0 false) (c7_4_1_2 false)
  | true => exact explicitParents 7 true ⟨4,1,1⟩ ⟨4,1,0⟩ ⟨4,1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_0 true) (c7_4_1_2 true)

private theorem c8_4_1_3 (s : Bool) :
    flight 8 (basis s) ⟨4,1,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,1,3⟩ ⟨4,1,2⟩ ⟨4,1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_2 false) (c7_4_1_4 false)
  | true => exact explicitParents 7 true ⟨4,1,3⟩ ⟨4,1,2⟩ ⟨4,1,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_2 true) (c7_4_1_4 true)

private theorem c8_4_1_5 (s : Bool) :
    flight 8 (basis s) ⟨4,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,1,5⟩ ⟨4,1,4⟩ ⟨4,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_4 false) (c7_4_1_6 false)
  | true => exact explicitParents 7 true ⟨4,1,5⟩ ⟨4,1,4⟩ ⟨4,1,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_1_4 true) (c7_4_1_6 true)

private theorem c8_4_3_m1 (s : Bool) :
    flight 8 (basis s) ⟨4,3,-1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,3,-1⟩ ⟨4,3,-2⟩ ⟨4,3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_m2 false) (c7_4_3_0 false)
  | true => exact explicitParents 7 true ⟨4,3,-1⟩ ⟨4,3,-2⟩ ⟨4,3,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_m2 true) (c7_4_3_0 true)

private theorem c8_4_3_1 (s : Bool) :
    flight 8 (basis s) ⟨4,3,1⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,3,1⟩ ⟨4,3,0⟩ ⟨4,3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_0 false) (c7_4_3_2 false)
  | true => exact explicitParents 7 true ⟨4,3,1⟩ ⟨4,3,0⟩ ⟨4,3,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_0 true) (c7_4_3_2 true)

private theorem c8_4_3_3 (s : Bool) :
    flight 8 (basis s) ⟨4,3,3⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,3,3⟩ ⟨4,3,2⟩ ⟨4,3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_2 false) (c7_4_3_4 false)
  | true => exact explicitParents 7 true ⟨4,3,3⟩ ⟨4,3,2⟩ ⟨4,3,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_2 true) (c7_4_3_4 true)

private theorem c8_4_3_5 (s : Bool) :
    flight 8 (basis s) ⟨4,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 7 false ⟨4,3,5⟩ ⟨4,3,4⟩ ⟨4,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_4 false) (c7_4_3_6 false)
  | true => exact explicitParents 7 true ⟨4,3,5⟩ ⟨4,3,4⟩ ⟨4,3,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c7_4_3_4 true) (c7_4_3_6 true)

private theorem c9_m3_m3_m1 (s : Bool) :
    flight 9 (basis s) ⟨-3,-3,-1⟩ = (if s then ⟨0,0,0,-3⟩ else ⟨0,0,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-3,-1⟩ ⟨-4,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,-2⟩ rfl rfl (c8_m4_m3_m1 false) (c8_m2_m3_m1 false)
  | true => exact explicitParents 8 true ⟨-3,-3,-1⟩ ⟨-4,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,0,0,0⟩ ⟨0,-1,2,0⟩ rfl rfl (c8_m4_m3_m1 true) (c8_m2_m3_m1 true)

private theorem c9_m3_m3_1 (s : Bool) :
    flight 9 (basis s) ⟨-3,-3,1⟩ = (if s then ⟨0,0,-3,0⟩ else ⟨0,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-3,1⟩ ⟨-4,-3,1⟩ ⟨-2,-3,1⟩ ⟨0,0,0,0⟩ ⟨0,2,-1,0⟩ rfl rfl (c8_m4_m3_1 false) (c8_m2_m3_1 false)
  | true => exact explicitParents 8 true ⟨-3,-3,1⟩ ⟨-4,-3,1⟩ ⟨-2,-3,1⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,-1⟩ rfl rfl (c8_m4_m3_1 true) (c8_m2_m3_1 true)

private theorem c9_m3_m3_3 (s : Bool) :
    flight 9 (basis s) ⟨-3,-3,3⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,1,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-3,3⟩ ⟨-4,-3,3⟩ ⟨-2,-3,3⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c8_m4_m3_3 false) (c8_m2_m3_3 false)
  | true => exact explicitParents 8 true ⟨-3,-3,3⟩ ⟨-4,-3,3⟩ ⟨-2,-3,3⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c8_m4_m3_3 true) (c8_m2_m3_3 true)

private theorem c9_m3_m3_5 (s : Bool) :
    flight 9 (basis s) ⟨-3,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-3,5⟩ ⟨-4,-3,5⟩ ⟨-2,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_m3_5 false) (c8_m2_m3_5 false)
  | true => exact explicitParents 8 true ⟨-3,-3,5⟩ ⟨-4,-3,5⟩ ⟨-2,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_m3_5 true) (c8_m2_m3_5 true)

private theorem c9_m3_m1_m1 (s : Bool) :
    flight 9 (basis s) ⟨-3,-1,-1⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨0,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-1,-1⟩ ⟨-4,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,0,0,0⟩ ⟨0,1,-2,0⟩ rfl rfl (c8_m4_m1_m1 false) (c8_m2_m1_m1 false)
  | true => exact explicitParents 8 true ⟨-3,-1,-1⟩ ⟨-4,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,0,0,0⟩ ⟨1,0,0,-2⟩ rfl rfl (c8_m4_m1_m1 true) (c8_m2_m1_m1 true)

private theorem c9_m3_m1_1 (s : Bool) :
    flight 9 (basis s) ⟨-3,-1,1⟩ = (if s then ⟨0,0,0,-1⟩ else ⟨0,0,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-1,1⟩ ⟨-4,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,-1⟩ rfl rfl (c8_m4_m1_1 false) (c8_m2_m1_1 false)
  | true => exact explicitParents 8 true ⟨-3,-1,1⟩ ⟨-4,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,0,0,0⟩ ⟨0,-2,-1,0⟩ rfl rfl (c8_m4_m1_1 true) (c8_m2_m1_1 true)

private theorem c9_m3_m1_3 (s : Bool) :
    flight 9 (basis s) ⟨-3,-1,3⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨0,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-1,3⟩ ⟨-4,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c8_m4_m1_3 false) (c8_m2_m1_3 false)
  | true => exact explicitParents 8 true ⟨-3,-1,3⟩ ⟨-4,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c8_m4_m1_3 true) (c8_m2_m1_3 true)

private theorem c9_m3_m1_5 (s : Bool) :
    flight 9 (basis s) ⟨-3,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,-1,5⟩ ⟨-4,-1,5⟩ ⟨-2,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_m1_5 false) (c8_m2_m1_5 false)
  | true => exact explicitParents 8 true ⟨-3,-1,5⟩ ⟨-4,-1,5⟩ ⟨-2,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_m1_5 true) (c8_m2_m1_5 true)

private theorem c9_m3_1_m1 (s : Bool) :
    flight 9 (basis s) ⟨-3,1,-1⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,1,-1⟩ ⟨-4,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,-2⟩ rfl rfl (c8_m4_1_m1 false) (c8_m2_1_m1 false)
  | true => exact explicitParents 8 true ⟨-3,1,-1⟩ ⟨-4,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,0,0,0⟩ ⟨0,-1,-2,0⟩ rfl rfl (c8_m4_1_m1 true) (c8_m2_1_m1 true)

private theorem c9_m3_1_1 (s : Bool) :
    flight 9 (basis s) ⟨-3,1,1⟩ = (if s then ⟨0,0,1,0⟩ else ⟨0,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,1,1⟩ ⟨-4,1,1⟩ ⟨-2,1,1⟩ ⟨0,0,0,0⟩ ⟨0,2,-1,0⟩ rfl rfl (c8_m4_1_1 false) (c8_m2_1_1 false)
  | true => exact explicitParents 8 true ⟨-3,1,1⟩ ⟨-4,1,1⟩ ⟨-2,1,1⟩ ⟨0,0,0,0⟩ ⟨2,0,0,-1⟩ rfl rfl (c8_m4_1_1 true) (c8_m2_1_1 true)

private theorem c9_m3_1_3 (s : Bool) :
    flight 9 (basis s) ⟨-3,1,3⟩ = (if s then ⟨0,0,0,1⟩ else ⟨0,0,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,1,3⟩ ⟨-4,1,3⟩ ⟨-2,1,3⟩ ⟨0,0,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c8_m4_1_3 false) (c8_m2_1_3 false)
  | true => exact explicitParents 8 true ⟨-3,1,3⟩ ⟨-4,1,3⟩ ⟨-2,1,3⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c8_m4_1_3 true) (c8_m2_1_3 true)

private theorem c9_m3_1_5 (s : Bool) :
    flight 9 (basis s) ⟨-3,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,1,5⟩ ⟨-4,1,5⟩ ⟨-2,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_1_5 false) (c8_m2_1_5 false)
  | true => exact explicitParents 8 true ⟨-3,1,5⟩ ⟨-4,1,5⟩ ⟨-2,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_1_5 true) (c8_m2_1_5 true)

private theorem c9_m3_3_m1 (s : Bool) :
    flight 9 (basis s) ⟨-3,3,-1⟩ = (if s then ⟨0,0,3,0⟩ else ⟨0,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,3,-1⟩ ⟨-4,3,-1⟩ ⟨-2,3,-1⟩ ⟨0,0,0,0⟩ ⟨0,1,-2,0⟩ rfl rfl (c8_m4_3_m1 false) (c8_m2_3_m1 false)
  | true => exact explicitParents 8 true ⟨-3,3,-1⟩ ⟨-4,3,-1⟩ ⟨-2,3,-1⟩ ⟨0,0,0,0⟩ ⟨1,0,0,2⟩ rfl rfl (c8_m4_3_m1 true) (c8_m2_3_m1 true)

private theorem c9_m3_3_1 (s : Bool) :
    flight 9 (basis s) ⟨-3,3,1⟩ = (if s then ⟨0,0,0,3⟩ else ⟨0,0,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,3,1⟩ ⟨-4,3,1⟩ ⟨-2,3,1⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,-1⟩ rfl rfl (c8_m4_3_1 false) (c8_m2_3_1 false)
  | true => exact explicitParents 8 true ⟨-3,3,1⟩ ⟨-4,3,1⟩ ⟨-2,3,1⟩ ⟨0,0,0,0⟩ ⟨0,2,-1,0⟩ rfl rfl (c8_m4_3_1 true) (c8_m2_3_1 true)

private theorem c9_m3_3_3 (s : Bool) :
    flight 9 (basis s) ⟨-3,3,3⟩ = (if s then ⟨0,0,-1,0⟩ else ⟨0,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,3,3⟩ ⟨-4,3,3⟩ ⟨-2,3,3⟩ ⟨0,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c8_m4_3_3 false) (c8_m2_3_3 false)
  | true => exact explicitParents 8 true ⟨-3,3,3⟩ ⟨-4,3,3⟩ ⟨-2,3,3⟩ ⟨0,0,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c8_m4_3_3 true) (c8_m2_3_3 true)

private theorem c9_m3_3_5 (s : Bool) :
    flight 9 (basis s) ⟨-3,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-3,3,5⟩ ⟨-4,3,5⟩ ⟨-2,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_3_5 false) (c8_m2_3_5 false)
  | true => exact explicitParents 8 true ⟨-3,3,5⟩ ⟨-4,3,5⟩ ⟨-2,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m4_3_5 true) (c8_m2_3_5 true)

private theorem c9_m1_m3_m1 (s : Bool) :
    flight 9 (basis s) ⟨-1,-3,-1⟩ = (if s then ⟨0,1,-2,0⟩ else ⟨1,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,-3,-1⟩ ⟨-1,0,0,-2⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_m3_m1 false) (c8_0_m3_m1 false)
  | true => exact explicitParents 8 true ⟨-1,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,-3,-1⟩ ⟨0,-1,2,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_m3_m1 true) (c8_0_m3_m1 true)

private theorem c9_m1_m3_1 (s : Bool) :
    flight 9 (basis s) ⟨-1,-3,1⟩ = (if s then ⟨-1,0,0,-2⟩ else ⟨0,1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-3,1⟩ ⟨-2,-3,1⟩ ⟨0,-3,1⟩ ⟨0,2,-1,0⟩ ⟨0,0,0,-2⟩ rfl rfl (c8_m2_m3_1 false) (c8_0_m3_1 false)
  | true => exact explicitParents 8 true ⟨-1,-3,1⟩ ⟨-2,-3,1⟩ ⟨0,-3,1⟩ ⟨-2,0,0,-1⟩ ⟨0,0,2,0⟩ rfl rfl (c8_m2_m3_1 true) (c8_0_m3_1 true)

private theorem c9_m1_m3_3 (s : Bool) :
    flight 9 (basis s) ⟨-1,-3,3⟩ = (if s then ⟨0,1,-2,0⟩ else ⟨1,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-3,3⟩ ⟨-2,-3,3⟩ ⟨0,-3,3⟩ ⟨1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_m3_3 false) (c8_0_m3_3 false)
  | true => exact explicitParents 8 true ⟨-1,-3,3⟩ ⟨-2,-3,3⟩ ⟨0,-3,3⟩ ⟨0,1,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_m3_3 true) (c8_0_m3_3 true)

private theorem c9_m1_m3_5 (s : Bool) :
    flight 9 (basis s) ⟨-1,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-3,5⟩ ⟨-2,-3,5⟩ ⟨0,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_m3_5 false) (c8_0_m3_5 false)
  | true => exact explicitParents 8 true ⟨-1,-3,5⟩ ⟨-2,-3,5⟩ ⟨0,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_m3_5 true) (c8_0_m3_5 true)

private theorem c9_m1_m1_m1 (s : Bool) :
    flight 9 (basis s) ⟨-1,-1,-1⟩ = (if s then ⟨3,0,0,2⟩ else ⟨0,-1,6,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩ ⟨0,1,-2,0⟩ ⟨2,0,0,4⟩ rfl rfl (c8_m2_m1_m1 false) (c8_0_m1_m1 false)
  | true => exact explicitParents 8 true ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩ ⟨1,0,0,-2⟩ ⟨0,-2,-4,0⟩ rfl rfl (c8_m2_m1_m1 true) (c8_0_m1_m1 true)

private theorem c9_m1_m1_1 (s : Bool) :
    flight 9 (basis s) ⟨-1,-1,1⟩ = (if s then ⟨0,-3,2,0⟩ else ⟨-1,0,0,-6⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩ ⟨-2,0,0,-1⟩ ⟨0,-4,2,0⟩ rfl rfl (c8_m2_m1_1 false) (c8_0_m1_1 false)
  | true => exact explicitParents 8 true ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩ ⟨0,-2,-1,0⟩ ⟨4,0,0,-2⟩ rfl rfl (c8_m2_m1_1 true) (c8_0_m1_1 true)

private theorem c9_m1_m1_3 (s : Bool) :
    flight 9 (basis s) ⟨-1,-1,3⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,3,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,-1,3⟩ ⟨0,3,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_m1_3 false) (c8_0_m1_3 false)
  | true => exact explicitParents 8 true ⟨-1,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,-1,3⟩ ⟨-1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_m1_3 true) (c8_0_m1_3 true)

private theorem c9_m1_m1_5 (s : Bool) :
    flight 9 (basis s) ⟨-1,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,-1,5⟩ ⟨-2,-1,5⟩ ⟨0,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_m1_5 false) (c8_0_m1_5 false)
  | true => exact explicitParents 8 true ⟨-1,-1,5⟩ ⟨-2,-1,5⟩ ⟨0,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_m1_5 true) (c8_0_m1_5 true)

private theorem c9_m1_1_m1 (s : Bool) :
    flight 9 (basis s) ⟨-1,1,-1⟩ = (if s then ⟨0,-3,-2,0⟩ else ⟨1,0,0,-6⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩ ⟨-1,0,0,-2⟩ ⟨0,-2,4,0⟩ rfl rfl (c8_m2_1_m1 false) (c8_0_1_m1 false)
  | true => exact explicitParents 8 true ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩ ⟨0,-1,-2,0⟩ ⟨2,0,0,-4⟩ rfl rfl (c8_m2_1_m1 true) (c8_0_1_m1 true)

private theorem c9_m1_1_1 (s : Bool) :
    flight 9 (basis s) ⟨-1,1,1⟩ = (if s then ⟨3,0,0,-2⟩ else ⟨0,1,6,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩ ⟨0,2,-1,0⟩ ⟨4,0,0,2⟩ rfl rfl (c8_m2_1_1 false) (c8_0_1_1 false)
  | true => exact explicitParents 8 true ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩ ⟨2,0,0,-1⟩ ⟨0,-4,-2,0⟩ rfl rfl (c8_m2_1_1 true) (c8_0_1_1 true)

private theorem c9_m1_1_3 (s : Bool) :
    flight 9 (basis s) ⟨-1,1,3⟩ = (if s then ⟨0,1,-2,0⟩ else ⟨-3,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,1,3⟩ ⟨-2,1,3⟩ ⟨0,1,3⟩ ⟨-3,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_1_3 false) (c8_0_1_3 false)
  | true => exact explicitParents 8 true ⟨-1,1,3⟩ ⟨-2,1,3⟩ ⟨0,1,3⟩ ⟨0,1,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_1_3 true) (c8_0_1_3 true)

private theorem c9_m1_1_5 (s : Bool) :
    flight 9 (basis s) ⟨-1,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,1,5⟩ ⟨-2,1,5⟩ ⟨0,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_1_5 false) (c8_0_1_5 false)
  | true => exact explicitParents 8 true ⟨-1,1,5⟩ ⟨-2,1,5⟩ ⟨0,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_1_5 true) (c8_0_1_5 true)

private theorem c9_m1_3_m1 (s : Bool) :
    flight 9 (basis s) ⟨-1,3,-1⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,-1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,3,-1⟩ ⟨-2,3,-1⟩ ⟨0,3,-1⟩ ⟨0,1,-2,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_3_m1 false) (c8_0_3_m1 false)
  | true => exact explicitParents 8 true ⟨-1,3,-1⟩ ⟨-2,3,-1⟩ ⟨0,3,-1⟩ ⟨1,0,0,2⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_3_m1 true) (c8_0_3_m1 true)

private theorem c9_m1_3_1 (s : Bool) :
    flight 9 (basis s) ⟨-1,3,1⟩ = (if s then ⟨0,1,2,0⟩ else ⟨-1,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,3,1⟩ ⟨-2,3,1⟩ ⟨0,3,1⟩ ⟨-2,0,0,-1⟩ ⟨0,0,-2,0⟩ rfl rfl (c8_m2_3_1 false) (c8_0_3_1 false)
  | true => exact explicitParents 8 true ⟨-1,3,1⟩ ⟨-2,3,1⟩ ⟨0,3,1⟩ ⟨0,2,-1,0⟩ ⟨0,0,0,2⟩ rfl rfl (c8_m2_3_1 true) (c8_0_3_1 true)

private theorem c9_m1_3_3 (s : Bool) :
    flight 9 (basis s) ⟨-1,3,3⟩ = (if s then ⟨-1,0,0,2⟩ else ⟨0,-1,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,3,3⟩ ⟨-2,3,3⟩ ⟨0,3,3⟩ ⟨0,-1,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c8_m2_3_3 false) (c8_0_3_3 false)
  | true => exact explicitParents 8 true ⟨-1,3,3⟩ ⟨-2,3,3⟩ ⟨0,3,3⟩ ⟨-1,0,0,0⟩ ⟨0,2,0,0⟩ rfl rfl (c8_m2_3_3 true) (c8_0_3_3 true)

private theorem c9_m1_3_5 (s : Bool) :
    flight 9 (basis s) ⟨-1,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨-1,3,5⟩ ⟨-2,3,5⟩ ⟨0,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_3_5 false) (c8_0_3_5 false)
  | true => exact explicitParents 8 true ⟨-1,3,5⟩ ⟨-2,3,5⟩ ⟨0,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_m2_3_5 true) (c8_0_3_5 true)

private theorem c9_1_m3_m1 (s : Bool) :
    flight 9 (basis s) ⟨1,-3,-1⟩ = (if s then ⟨-2,0,0,-1⟩ else ⟨0,2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-3,-1⟩ ⟨0,-3,-1⟩ ⟨2,-3,-1⟩ ⟨0,2,0,0⟩ ⟨1,0,0,-2⟩ rfl rfl (c8_0_m3_m1 false) (c8_2_m3_m1 false)
  | true => exact explicitParents 8 true ⟨1,-3,-1⟩ ⟨0,-3,-1⟩ ⟨2,-3,-1⟩ ⟨-2,0,0,0⟩ ⟨0,1,2,0⟩ rfl rfl (c8_0_m3_m1 true) (c8_2_m3_m1 true)

private theorem c9_1_m3_1 (s : Bool) :
    flight 9 (basis s) ⟨1,-3,1⟩ = (if s then ⟨0,2,-1,0⟩ else ⟨2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-3,1⟩ ⟨0,-3,1⟩ ⟨2,-3,1⟩ ⟨0,0,0,-2⟩ ⟨0,2,1,0⟩ rfl rfl (c8_0_m3_1 false) (c8_2_m3_1 false)
  | true => exact explicitParents 8 true ⟨1,-3,1⟩ ⟨0,-3,1⟩ ⟨2,-3,1⟩ ⟨0,0,2,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c8_0_m3_1 true) (c8_2_m3_1 true)

private theorem c9_1_m3_3 (s : Bool) :
    flight 9 (basis s) ⟨1,-3,3⟩ = (if s then ⟨-2,0,0,-1⟩ else ⟨0,2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-3,3⟩ ⟨0,-3,3⟩ ⟨2,-3,3⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c8_0_m3_3 false) (c8_2_m3_3 false)
  | true => exact explicitParents 8 true ⟨1,-3,3⟩ ⟨0,-3,3⟩ ⟨2,-3,3⟩ ⟨-2,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c8_0_m3_3 true) (c8_2_m3_3 true)

private theorem c9_1_m3_5 (s : Bool) :
    flight 9 (basis s) ⟨1,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-3,5⟩ ⟨0,-3,5⟩ ⟨2,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_m3_5 false) (c8_2_m3_5 false)
  | true => exact explicitParents 8 true ⟨1,-3,5⟩ ⟨0,-3,5⟩ ⟨2,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_m3_5 true) (c8_2_m3_5 true)

private theorem c9_1_m1_m1 (s : Bool) :
    flight 9 (basis s) ⟨1,-1,-1⟩ = (if s then ⟨0,-6,1,0⟩ else ⟨-2,0,0,-3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩ ⟨2,0,0,4⟩ ⟨0,-1,2,0⟩ rfl rfl (c8_0_m1_m1 false) (c8_2_m1_m1 false)
  | true => exact explicitParents 8 true ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩ ⟨0,-2,-4,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c8_0_m1_m1 true) (c8_2_m1_m1 true)

private theorem c9_1_m1_1 (s : Bool) :
    flight 9 (basis s) ⟨1,-1,1⟩ = (if s then ⟨6,0,0,1⟩ else ⟨0,-2,3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩ ⟨0,-4,2,0⟩ ⟨2,0,0,1⟩ rfl rfl (c8_0_m1_1 false) (c8_2_m1_1 false)
  | true => exact explicitParents 8 true ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩ ⟨4,0,0,-2⟩ ⟨0,2,1,0⟩ rfl rfl (c8_0_m1_1 true) (c8_2_m1_1 true)

private theorem c9_1_m1_3 (s : Bool) :
    flight 9 (basis s) ⟨1,-1,3⟩ = (if s then ⟨0,2,-3,0⟩ else ⟨-2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-1,3⟩ ⟨0,-1,3⟩ ⟨2,-1,3⟩ ⟨-2,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c8_0_m1_3 false) (c8_2_m1_3 false)
  | true => exact explicitParents 8 true ⟨1,-1,3⟩ ⟨0,-1,3⟩ ⟨2,-1,3⟩ ⟨0,2,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c8_0_m1_3 true) (c8_2_m1_3 true)

private theorem c9_1_m1_5 (s : Bool) :
    flight 9 (basis s) ⟨1,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,-1,5⟩ ⟨0,-1,5⟩ ⟨2,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_m1_5 false) (c8_2_m1_5 false)
  | true => exact explicitParents 8 true ⟨1,-1,5⟩ ⟨0,-1,5⟩ ⟨2,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_m1_5 true) (c8_2_m1_5 true)

private theorem c9_1_1_m1 (s : Bool) :
    flight 9 (basis s) ⟨1,1,-1⟩ = (if s then ⟨6,0,0,-1⟩ else ⟨0,2,3,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩ ⟨0,-2,4,0⟩ ⟨1,0,0,2⟩ rfl rfl (c8_0_1_m1 false) (c8_2_1_m1 false)
  | true => exact explicitParents 8 true ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩ ⟨2,0,0,-4⟩ ⟨0,1,2,0⟩ rfl rfl (c8_0_1_m1 true) (c8_2_1_m1 true)

private theorem c9_1_1_1 (s : Bool) :
    flight 9 (basis s) ⟨1,1,1⟩ = (if s then ⟨0,-6,-1,0⟩ else ⟨2,0,0,-3⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩ ⟨4,0,0,2⟩ ⟨0,-2,1,0⟩ rfl rfl (c8_0_1_1 false) (c8_2_1_1 false)
  | true => exact explicitParents 8 true ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩ ⟨0,-4,-2,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c8_0_1_1 true) (c8_2_1_1 true)

private theorem c9_1_1_3 (s : Bool) :
    flight 9 (basis s) ⟨1,1,3⟩ = (if s then ⟨-2,0,0,3⟩ else ⟨0,2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,1,3⟩ ⟨0,1,3⟩ ⟨2,1,3⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c8_0_1_3 false) (c8_2_1_3 false)
  | true => exact explicitParents 8 true ⟨1,1,3⟩ ⟨0,1,3⟩ ⟨2,1,3⟩ ⟨-2,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c8_0_1_3 true) (c8_2_1_3 true)

private theorem c9_1_1_5 (s : Bool) :
    flight 9 (basis s) ⟨1,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,1,5⟩ ⟨0,1,5⟩ ⟨2,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_1_5 false) (c8_2_1_5 false)
  | true => exact explicitParents 8 true ⟨1,1,5⟩ ⟨0,1,5⟩ ⟨2,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_1_5 true) (c8_2_1_5 true)

private theorem c9_1_3_m1 (s : Bool) :
    flight 9 (basis s) ⟨1,3,-1⟩ = (if s then ⟨0,2,1,0⟩ else ⟨-2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,3,-1⟩ ⟨0,3,-1⟩ ⟨2,3,-1⟩ ⟨-2,0,0,0⟩ ⟨0,-1,-2,0⟩ rfl rfl (c8_0_3_m1 false) (c8_2_3_m1 false)
  | true => exact explicitParents 8 true ⟨1,3,-1⟩ ⟨0,3,-1⟩ ⟨2,3,-1⟩ ⟨0,2,0,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c8_0_3_m1 true) (c8_2_3_m1 true)

private theorem c9_1_3_1 (s : Bool) :
    flight 9 (basis s) ⟨1,3,1⟩ = (if s then ⟨-2,0,0,1⟩ else ⟨0,-2,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,3,1⟩ ⟨0,3,1⟩ ⟨2,3,1⟩ ⟨0,0,-2,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c8_0_3_1 false) (c8_2_3_1 false)
  | true => exact explicitParents 8 true ⟨1,3,1⟩ ⟨0,3,1⟩ ⟨2,3,1⟩ ⟨0,0,0,2⟩ ⟨0,2,1,0⟩ rfl rfl (c8_0_3_1 true) (c8_2_3_1 true)

private theorem c9_1_3_3 (s : Bool) :
    flight 9 (basis s) ⟨1,3,3⟩ = (if s then ⟨0,2,1,0⟩ else ⟨-2,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,3,3⟩ ⟨0,3,3⟩ ⟨2,3,3⟩ ⟨-2,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c8_0_3_3 false) (c8_2_3_3 false)
  | true => exact explicitParents 8 true ⟨1,3,3⟩ ⟨0,3,3⟩ ⟨2,3,3⟩ ⟨0,2,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c8_0_3_3 true) (c8_2_3_3 true)

private theorem c9_1_3_5 (s : Bool) :
    flight 9 (basis s) ⟨1,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨1,3,5⟩ ⟨0,3,5⟩ ⟨2,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_3_5 false) (c8_2_3_5 false)
  | true => exact explicitParents 8 true ⟨1,3,5⟩ ⟨0,3,5⟩ ⟨2,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_0_3_5 true) (c8_2_3_5 true)

private theorem c9_3_m3_m1 (s : Bool) :
    flight 9 (basis s) ⟨3,-3,-1⟩ = (if s then ⟨0,3,0,0⟩ else ⟨3,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-3,-1⟩ ⟨2,-3,-1⟩ ⟨4,-3,-1⟩ ⟨1,0,0,-2⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_m1 false) (c8_4_m3_m1 false)
  | true => exact explicitParents 8 true ⟨3,-3,-1⟩ ⟨2,-3,-1⟩ ⟨4,-3,-1⟩ ⟨0,1,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_m1 true) (c8_4_m3_m1 true)

private theorem c9_3_m3_1 (s : Bool) :
    flight 9 (basis s) ⟨3,-3,1⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,3,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-3,1⟩ ⟨2,-3,1⟩ ⟨4,-3,1⟩ ⟨0,2,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_1 false) (c8_4_m3_1 false)
  | true => exact explicitParents 8 true ⟨3,-3,1⟩ ⟨2,-3,1⟩ ⟨4,-3,1⟩ ⟨-2,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_1 true) (c8_4_m3_1 true)

private theorem c9_3_m3_3 (s : Bool) :
    flight 9 (basis s) ⟨3,-3,3⟩ = (if s then ⟨0,-1,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-3,3⟩ ⟨2,-3,3⟩ ⟨4,-3,3⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_3 false) (c8_4_m3_3 false)
  | true => exact explicitParents 8 true ⟨3,-3,3⟩ ⟨2,-3,3⟩ ⟨4,-3,3⟩ ⟨0,-1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_3 true) (c8_4_m3_3 true)

private theorem c9_3_m3_5 (s : Bool) :
    flight 9 (basis s) ⟨3,-3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-3,5⟩ ⟨2,-3,5⟩ ⟨4,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_5 false) (c8_4_m3_5 false)
  | true => exact explicitParents 8 true ⟨3,-3,5⟩ ⟨2,-3,5⟩ ⟨4,-3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m3_5 true) (c8_4_m3_5 true)

private theorem c9_3_m1_m1 (s : Bool) :
    flight 9 (basis s) ⟨3,-1,-1⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-1,-1⟩ ⟨2,-1,-1⟩ ⟨4,-1,-1⟩ ⟨0,-1,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_m1 false) (c8_4_m1_m1 false)
  | true => exact explicitParents 8 true ⟨3,-1,-1⟩ ⟨2,-1,-1⟩ ⟨4,-1,-1⟩ ⟨-1,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_m1 true) (c8_4_m1_m1 true)

private theorem c9_3_m1_1 (s : Bool) :
    flight 9 (basis s) ⟨3,-1,1⟩ = (if s then ⟨0,3,0,0⟩ else ⟨1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-1,1⟩ ⟨2,-1,1⟩ ⟨4,-1,1⟩ ⟨2,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_1 false) (c8_4_m1_1 false)
  | true => exact explicitParents 8 true ⟨3,-1,1⟩ ⟨2,-1,1⟩ ⟨4,-1,1⟩ ⟨0,2,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_1 true) (c8_4_m1_1 true)

private theorem c9_3_m1_3 (s : Bool) :
    flight 9 (basis s) ⟨3,-1,3⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-1,3⟩ ⟨2,-1,3⟩ ⟨4,-1,3⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_3 false) (c8_4_m1_3 false)
  | true => exact explicitParents 8 true ⟨3,-1,3⟩ ⟨2,-1,3⟩ ⟨4,-1,3⟩ ⟨-3,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_3 true) (c8_4_m1_3 true)

private theorem c9_3_m1_5 (s : Bool) :
    flight 9 (basis s) ⟨3,-1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,-1,5⟩ ⟨2,-1,5⟩ ⟨4,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_5 false) (c8_4_m1_5 false)
  | true => exact explicitParents 8 true ⟨3,-1,5⟩ ⟨2,-1,5⟩ ⟨4,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_m1_5 true) (c8_4_m1_5 true)

private theorem c9_3_1_m1 (s : Bool) :
    flight 9 (basis s) ⟨3,1,-1⟩ = (if s then ⟨0,3,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,1,-1⟩ ⟨2,1,-1⟩ ⟨4,1,-1⟩ ⟨1,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_m1 false) (c8_4_1_m1 false)
  | true => exact explicitParents 8 true ⟨3,1,-1⟩ ⟨2,1,-1⟩ ⟨4,1,-1⟩ ⟨0,1,2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_m1 true) (c8_4_1_m1 true)

private theorem c9_3_1_1 (s : Bool) :
    flight 9 (basis s) ⟨3,1,1⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,-1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,1,1⟩ ⟨2,1,1⟩ ⟨4,1,1⟩ ⟨0,-2,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_1 false) (c8_4_1_1 false)
  | true => exact explicitParents 8 true ⟨3,1,1⟩ ⟨2,1,1⟩ ⟨4,1,1⟩ ⟨-2,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_1 true) (c8_4_1_1 true)

private theorem c9_3_1_3 (s : Bool) :
    flight 9 (basis s) ⟨3,1,3⟩ = (if s then ⟨0,3,0,0⟩ else ⟨-1,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,1,3⟩ ⟨2,1,3⟩ ⟨4,1,3⟩ ⟨-1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_3 false) (c8_4_1_3 false)
  | true => exact explicitParents 8 true ⟨3,1,3⟩ ⟨2,1,3⟩ ⟨4,1,3⟩ ⟨0,3,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_3 true) (c8_4_1_3 true)

private theorem c9_3_1_5 (s : Bool) :
    flight 9 (basis s) ⟨3,1,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,1,5⟩ ⟨2,1,5⟩ ⟨4,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_5 false) (c8_4_1_5 false)
  | true => exact explicitParents 8 true ⟨3,1,5⟩ ⟨2,1,5⟩ ⟨4,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_1_5 true) (c8_4_1_5 true)

private theorem c9_3_3_m1 (s : Bool) :
    flight 9 (basis s) ⟨3,3,-1⟩ = (if s then ⟨-3,0,0,0⟩ else ⟨0,-3,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,3,-1⟩ ⟨2,3,-1⟩ ⟨4,3,-1⟩ ⟨0,-1,-2,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_m1 false) (c8_4_3_m1 false)
  | true => exact explicitParents 8 true ⟨3,3,-1⟩ ⟨2,3,-1⟩ ⟨4,3,-1⟩ ⟨-1,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_m1 true) (c8_4_3_m1 true)

private theorem c9_3_3_1 (s : Bool) :
    flight 9 (basis s) ⟨3,3,1⟩ = (if s then ⟨0,3,0,0⟩ else ⟨-3,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,3,1⟩ ⟨2,3,1⟩ ⟨4,3,1⟩ ⟨-2,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_1 false) (c8_4_3_1 false)
  | true => exact explicitParents 8 true ⟨3,3,1⟩ ⟨2,3,1⟩ ⟨4,3,1⟩ ⟨0,2,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_1 true) (c8_4_3_1 true)

private theorem c9_3_3_3 (s : Bool) :
    flight 9 (basis s) ⟨3,3,3⟩ = (if s then ⟨1,0,0,0⟩ else ⟨0,1,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,3,3⟩ ⟨2,3,3⟩ ⟨4,3,3⟩ ⟨0,1,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_3 false) (c8_4_3_3 false)
  | true => exact explicitParents 8 true ⟨3,3,3⟩ ⟨2,3,3⟩ ⟨4,3,3⟩ ⟨1,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_3 true) (c8_4_3_3 true)

private theorem c9_3_3_5 (s : Bool) :
    flight 9 (basis s) ⟨3,3,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 8 false ⟨3,3,5⟩ ⟨2,3,5⟩ ⟨4,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_5 false) (c8_4_3_5 false)
  | true => exact explicitParents 8 true ⟨3,3,5⟩ ⟨2,3,5⟩ ⟨4,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c8_2_3_5 true) (c8_4_3_5 true)

private theorem c10_m3_m2_m1 (s : Bool) :
    flight 10 (basis s) ⟨-3,-2,-1⟩ = (if s then ⟨3,0,0,1⟩ else ⟨0,-3,3,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,-2,-1⟩ ⟨-3,-3,-1⟩ ⟨-3,-1,-1⟩ ⟨0,0,-3,0⟩ ⟨0,0,0,3⟩ rfl rfl (c9_m3_m3_m1 false) (c9_m3_m1_m1 false)
  | true => exact explicitParents 9 true ⟨-3,-2,-1⟩ ⟨-3,-3,-1⟩ ⟨-3,-1,-1⟩ ⟨0,0,0,-3⟩ ⟨0,0,-1,0⟩ rfl rfl (c9_m3_m3_m1 true) (c9_m3_m1_m1 true)

private theorem c10_m3_m2_1 (s : Bool) :
    flight 10 (basis s) ⟨-3,-2,1⟩ = (if s then ⟨0,-3,-1,0⟩ else ⟨-3,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,-2,1⟩ ⟨-3,-3,1⟩ ⟨-3,-1,1⟩ ⟨0,0,0,3⟩ ⟨0,0,-3,0⟩ rfl rfl (c9_m3_m3_1 false) (c9_m3_m1_1 false)
  | true => exact explicitParents 9 true ⟨-3,-2,1⟩ ⟨-3,-3,1⟩ ⟨-3,-1,1⟩ ⟨0,0,-3,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c9_m3_m3_1 true) (c9_m3_m1_1 true)

private theorem c10_m3_m2_3 (s : Bool) :
    flight 10 (basis s) ⟨-3,-2,3⟩ = (if s then ⟨-1,0,0,1⟩ else ⟨0,1,3,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,-2,3⟩ ⟨-3,-3,3⟩ ⟨-3,-1,3⟩ ⟨0,0,1,0⟩ ⟨0,0,0,3⟩ rfl rfl (c9_m3_m3_3 false) (c9_m3_m1_3 false)
  | true => exact explicitParents 9 true ⟨-3,-2,3⟩ ⟨-3,-3,3⟩ ⟨-3,-1,3⟩ ⟨0,0,0,1⟩ ⟨0,0,-1,0⟩ rfl rfl (c9_m3_m3_3 true) (c9_m3_m1_3 true)

private theorem c10_m3_m2_5 (s : Bool) :
    flight 10 (basis s) ⟨-3,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,-2,5⟩ ⟨-3,-3,5⟩ ⟨-3,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_m3_5 false) (c9_m3_m1_5 false)
  | true => exact explicitParents 9 true ⟨-3,-2,5⟩ ⟨-3,-3,5⟩ ⟨-3,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_m3_5 true) (c9_m3_m1_5 true)

private theorem c10_m3_0_m1 (s : Bool) :
    flight 10 (basis s) ⟨-3,0,-1⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨-3,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,0,-1⟩ ⟨-3,-1,-1⟩ ⟨-3,1,-1⟩ ⟨0,0,0,3⟩ ⟨0,0,-3,0⟩ rfl rfl (c9_m3_m1_m1 false) (c9_m3_1_m1 false)
  | true => exact explicitParents 9 true ⟨-3,0,-1⟩ ⟨-3,-1,-1⟩ ⟨-3,1,-1⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,1⟩ rfl rfl (c9_m3_m1_m1 true) (c9_m3_1_m1 true)

private theorem c10_m3_0_1 (s : Bool) :
    flight 10 (basis s) ⟨-3,0,1⟩ = (if s then ⟨1,0,0,-1⟩ else ⟨0,-3,3,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,0,1⟩ ⟨-3,-1,1⟩ ⟨-3,1,1⟩ ⟨0,0,-3,0⟩ ⟨0,0,0,3⟩ rfl rfl (c9_m3_m1_1 false) (c9_m3_1_1 false)
  | true => exact explicitParents 9 true ⟨-3,0,1⟩ ⟨-3,-1,1⟩ ⟨-3,1,1⟩ ⟨0,0,0,-1⟩ ⟨0,0,1,0⟩ rfl rfl (c9_m3_m1_1 true) (c9_m3_1_1 true)

private theorem c10_m3_0_3 (s : Bool) :
    flight 10 (basis s) ⟨-3,0,3⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨-3,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,0,3⟩ ⟨-3,-1,3⟩ ⟨-3,1,3⟩ ⟨0,0,0,3⟩ ⟨0,0,-3,0⟩ rfl rfl (c9_m3_m1_3 false) (c9_m3_1_3 false)
  | true => exact explicitParents 9 true ⟨-3,0,3⟩ ⟨-3,-1,3⟩ ⟨-3,1,3⟩ ⟨0,0,-1,0⟩ ⟨0,0,0,1⟩ rfl rfl (c9_m3_m1_3 true) (c9_m3_1_3 true)

private theorem c10_m3_0_5 (s : Bool) :
    flight 10 (basis s) ⟨-3,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,0,5⟩ ⟨-3,-1,5⟩ ⟨-3,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_m1_5 false) (c9_m3_1_5 false)
  | true => exact explicitParents 9 true ⟨-3,0,5⟩ ⟨-3,-1,5⟩ ⟨-3,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_m1_5 true) (c9_m3_1_5 true)

private theorem c10_m3_2_m1 (s : Bool) :
    flight 10 (basis s) ⟨-3,2,-1⟩ = (if s then ⟨-1,0,0,-3⟩ else ⟨0,-3,3,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,2,-1⟩ ⟨-3,1,-1⟩ ⟨-3,3,-1⟩ ⟨0,0,-3,0⟩ ⟨0,0,0,3⟩ rfl rfl (c9_m3_1_m1 false) (c9_m3_3_m1 false)
  | true => exact explicitParents 9 true ⟨-3,2,-1⟩ ⟨-3,1,-1⟩ ⟨-3,3,-1⟩ ⟨0,0,0,1⟩ ⟨0,0,3,0⟩ rfl rfl (c9_m3_1_m1 true) (c9_m3_3_m1 true)

private theorem c10_m3_2_1 (s : Bool) :
    flight 10 (basis s) ⟨-3,2,1⟩ = (if s then ⟨0,1,3,0⟩ else ⟨-3,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,2,1⟩ ⟨-3,1,1⟩ ⟨-3,3,1⟩ ⟨0,0,0,3⟩ ⟨0,0,-3,0⟩ rfl rfl (c9_m3_1_1 false) (c9_m3_3_1 false)
  | true => exact explicitParents 9 true ⟨-3,2,1⟩ ⟨-3,1,1⟩ ⟨-3,3,1⟩ ⟨0,0,1,0⟩ ⟨0,0,0,3⟩ rfl rfl (c9_m3_1_1 true) (c9_m3_3_1 true)

private theorem c10_m3_2_3 (s : Bool) :
    flight 10 (basis s) ⟨-3,2,3⟩ = (if s then ⟨-1,0,0,1⟩ else ⟨0,-3,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,2,3⟩ ⟨-3,1,3⟩ ⟨-3,3,3⟩ ⟨0,0,-3,0⟩ ⟨0,0,0,-1⟩ rfl rfl (c9_m3_1_3 false) (c9_m3_3_3 false)
  | true => exact explicitParents 9 true ⟨-3,2,3⟩ ⟨-3,1,3⟩ ⟨-3,3,3⟩ ⟨0,0,0,1⟩ ⟨0,0,-1,0⟩ rfl rfl (c9_m3_1_3 true) (c9_m3_3_3 true)

private theorem c10_m3_2_5 (s : Bool) :
    flight 10 (basis s) ⟨-3,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-3,2,5⟩ ⟨-3,1,5⟩ ⟨-3,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_1_5 false) (c9_m3_3_5 false)
  | true => exact explicitParents 9 true ⟨-3,2,5⟩ ⟨-3,1,5⟩ ⟨-3,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m3_1_5 true) (c9_m3_3_5 true)

private theorem c10_m1_m2_m1 (s : Bool) :
    flight 10 (basis s) ⟨-1,-2,-1⟩ = (if s then ⟨0,-1,5,0⟩ else ⟨-1,0,0,-7⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩ ⟨1,0,0,2⟩ ⟨0,-1,6,0⟩ rfl rfl (c9_m1_m3_m1 false) (c9_m1_m1_m1 false)
  | true => exact explicitParents 9 true ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩ ⟨0,1,-2,0⟩ ⟨3,0,0,2⟩ rfl rfl (c9_m1_m3_m1 true) (c9_m1_m1_m1 true)

private theorem c10_m1_m2_1 (s : Bool) :
    flight 10 (basis s) ⟨-1,-2,1⟩ = (if s then ⟨1,0,0,-5⟩ else ⟨0,-1,-7,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,-2,1⟩ ⟨-1,-3,1⟩ ⟨-1,-1,1⟩ ⟨0,1,-2,0⟩ ⟨-1,0,0,-6⟩ rfl rfl (c9_m1_m3_1 false) (c9_m1_m1_1 false)
  | true => exact explicitParents 9 true ⟨-1,-2,1⟩ ⟨-1,-3,1⟩ ⟨-1,-1,1⟩ ⟨-1,0,0,-2⟩ ⟨0,-3,2,0⟩ rfl rfl (c9_m1_m3_1 true) (c9_m1_m1_1 true)

private theorem c10_m1_m2_3 (s : Bool) :
    flight 10 (basis s) ⟨-1,-2,3⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨-1,0,0,5⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,-2,3⟩ ⟨-1,-3,3⟩ ⟨-1,-1,3⟩ ⟨1,0,0,2⟩ ⟨0,3,-2,0⟩ rfl rfl (c9_m1_m3_3 false) (c9_m1_m1_3 false)
  | true => exact explicitParents 9 true ⟨-1,-2,3⟩ ⟨-1,-3,3⟩ ⟨-1,-1,3⟩ ⟨0,1,-2,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c9_m1_m3_3 true) (c9_m1_m1_3 true)

private theorem c10_m1_m2_5 (s : Bool) :
    flight 10 (basis s) ⟨-1,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,-2,5⟩ ⟨-1,-3,5⟩ ⟨-1,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_m3_5 false) (c9_m1_m1_5 false)
  | true => exact explicitParents 9 true ⟨-1,-2,5⟩ ⟨-1,-3,5⟩ ⟨-1,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_m3_5 true) (c9_m1_m1_5 true)

private theorem c10_m1_0_m1 (s : Bool) :
    flight 10 (basis s) ⟨-1,0,-1⟩ = (if s then ⟨1,0,0,-1⟩ else ⟨0,5,-5,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,0,-1⟩ ⟨-1,-1,-1⟩ ⟨-1,1,-1⟩ ⟨0,-1,6,0⟩ ⟨1,0,0,-6⟩ rfl rfl (c9_m1_m1_m1 false) (c9_m1_1_m1 false)
  | true => exact explicitParents 9 true ⟨-1,0,-1⟩ ⟨-1,-1,-1⟩ ⟨-1,1,-1⟩ ⟨3,0,0,2⟩ ⟨0,-3,-2,0⟩ rfl rfl (c9_m1_m1_m1 true) (c9_m1_1_m1 true)

private theorem c10_m1_0_1 (s : Bool) :
    flight 10 (basis s) ⟨-1,0,1⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨5,0,0,-5⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩ ⟨-1,0,0,-6⟩ ⟨0,1,6,0⟩ rfl rfl (c9_m1_m1_1 false) (c9_m1_1_1 false)
  | true => exact explicitParents 9 true ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩ ⟨0,-3,2,0⟩ ⟨3,0,0,-2⟩ rfl rfl (c9_m1_m1_1 true) (c9_m1_1_1 true)

private theorem c10_m1_0_3 (s : Bool) :
    flight 10 (basis s) ⟨-1,0,3⟩ = (if s then ⟨-3,0,0,3⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,0,3⟩ ⟨-1,-1,3⟩ ⟨-1,1,3⟩ ⟨0,3,-2,0⟩ ⟨-3,0,0,2⟩ rfl rfl (c9_m1_m1_3 false) (c9_m1_1_3 false)
  | true => exact explicitParents 9 true ⟨-1,0,3⟩ ⟨-1,-1,3⟩ ⟨-1,1,3⟩ ⟨-1,0,0,2⟩ ⟨0,1,-2,0⟩ rfl rfl (c9_m1_m1_3 true) (c9_m1_1_3 true)

private theorem c10_m1_0_5 (s : Bool) :
    flight 10 (basis s) ⟨-1,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,0,5⟩ ⟨-1,-1,5⟩ ⟨-1,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_m1_5 false) (c9_m1_1_5 false)
  | true => exact explicitParents 9 true ⟨-1,0,5⟩ ⟨-1,-1,5⟩ ⟨-1,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_m1_5 true) (c9_m1_1_5 true)

private theorem c10_m1_2_m1 (s : Bool) :
    flight 10 (basis s) ⟨-1,2,-1⟩ = (if s then ⟨0,-5,1,0⟩ else ⟨7,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,2,-1⟩ ⟨-1,1,-1⟩ ⟨-1,3,-1⟩ ⟨1,0,0,-6⟩ ⟨0,-1,-2,0⟩ rfl rfl (c9_m1_1_m1 false) (c9_m1_3_m1 false)
  | true => exact explicitParents 9 true ⟨-1,2,-1⟩ ⟨-1,1,-1⟩ ⟨-1,3,-1⟩ ⟨0,-3,-2,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c9_m1_1_m1 true) (c9_m1_3_m1 true)

private theorem c10_m1_2_1 (s : Bool) :
    flight 10 (basis s) ⟨-1,2,1⟩ = (if s then ⟨5,0,0,-1⟩ else ⟨0,7,1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,2,1⟩ ⟨-1,1,1⟩ ⟨-1,3,1⟩ ⟨0,1,6,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c9_m1_1_1 false) (c9_m1_3_1 false)
  | true => exact explicitParents 9 true ⟨-1,2,1⟩ ⟨-1,1,1⟩ ⟨-1,3,1⟩ ⟨3,0,0,-2⟩ ⟨0,1,2,0⟩ rfl rfl (c9_m1_1_1 true) (c9_m1_3_1 true)

private theorem c10_m1_2_3 (s : Bool) :
    flight 10 (basis s) ⟨-1,2,3⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨-5,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,2,3⟩ ⟨-1,1,3⟩ ⟨-1,3,3⟩ ⟨-3,0,0,2⟩ ⟨0,-1,-2,0⟩ rfl rfl (c9_m1_1_3 false) (c9_m1_3_3 false)
  | true => exact explicitParents 9 true ⟨-1,2,3⟩ ⟨-1,1,3⟩ ⟨-1,3,3⟩ ⟨0,1,-2,0⟩ ⟨-1,0,0,2⟩ rfl rfl (c9_m1_1_3 true) (c9_m1_3_3 true)

private theorem c10_m1_2_5 (s : Bool) :
    flight 10 (basis s) ⟨-1,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨-1,2,5⟩ ⟨-1,1,5⟩ ⟨-1,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_1_5 false) (c9_m1_3_5 false)
  | true => exact explicitParents 9 true ⟨-1,2,5⟩ ⟨-1,1,5⟩ ⟨-1,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_m1_1_5 true) (c9_m1_3_5 true)

private theorem c10_1_m2_m1 (s : Bool) :
    flight 10 (basis s) ⟨1,-2,-1⟩ = (if s then ⟨-1,0,0,-7⟩ else ⟨0,1,-5,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩ ⟨0,2,-1,0⟩ ⟨-2,0,0,-3⟩ rfl rfl (c9_1_m3_m1 false) (c9_1_m1_m1 false)
  | true => exact explicitParents 9 true ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩ ⟨-2,0,0,-1⟩ ⟨0,-6,1,0⟩ rfl rfl (c9_1_m3_m1 true) (c9_1_m1_m1 true)

private theorem c10_1_m2_1 (s : Bool) :
    flight 10 (basis s) ⟨1,-2,1⟩ = (if s then ⟨0,1,7,0⟩ else ⟨1,0,0,-5⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,-2,1⟩ ⟨1,-3,1⟩ ⟨1,-1,1⟩ ⟨2,0,0,1⟩ ⟨0,-2,3,0⟩ rfl rfl (c9_1_m3_1 false) (c9_1_m1_1 false)
  | true => exact explicitParents 9 true ⟨1,-2,1⟩ ⟨1,-3,1⟩ ⟨1,-1,1⟩ ⟨0,2,-1,0⟩ ⟨6,0,0,1⟩ rfl rfl (c9_1_m3_1 true) (c9_1_m1_1 true)

private theorem c10_1_m2_3 (s : Bool) :
    flight 10 (basis s) ⟨1,-2,3⟩ = (if s then ⟨-1,0,0,5⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,-2,3⟩ ⟨1,-3,3⟩ ⟨1,-1,3⟩ ⟨0,2,-1,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c9_1_m3_3 false) (c9_1_m1_3 false)
  | true => exact explicitParents 9 true ⟨1,-2,3⟩ ⟨1,-3,3⟩ ⟨1,-1,3⟩ ⟨-2,0,0,-1⟩ ⟨0,2,-3,0⟩ rfl rfl (c9_1_m3_3 true) (c9_1_m1_3 true)

private theorem c10_1_m2_5 (s : Bool) :
    flight 10 (basis s) ⟨1,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,-2,5⟩ ⟨1,-3,5⟩ ⟨1,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_m3_5 false) (c9_1_m1_5 false)
  | true => exact explicitParents 9 true ⟨1,-2,5⟩ ⟨1,-3,5⟩ ⟨1,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_m3_5 true) (c9_1_m1_5 true)

private theorem c10_1_0_m1 (s : Bool) :
    flight 10 (basis s) ⟨1,0,-1⟩ = (if s then ⟨0,-5,5,0⟩ else ⟨1,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,0,-1⟩ ⟨1,-1,-1⟩ ⟨1,1,-1⟩ ⟨-2,0,0,-3⟩ ⟨0,2,3,0⟩ rfl rfl (c9_1_m1_m1 false) (c9_1_1_m1 false)
  | true => exact explicitParents 9 true ⟨1,0,-1⟩ ⟨1,-1,-1⟩ ⟨1,1,-1⟩ ⟨0,-6,1,0⟩ ⟨6,0,0,-1⟩ rfl rfl (c9_1_m1_m1 true) (c9_1_1_m1 true)

private theorem c10_1_0_1 (s : Bool) :
    flight 10 (basis s) ⟨1,0,1⟩ = (if s then ⟨5,0,0,-5⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩ ⟨0,-2,3,0⟩ ⟨2,0,0,-3⟩ rfl rfl (c9_1_m1_1 false) (c9_1_1_1 false)
  | true => exact explicitParents 9 true ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩ ⟨6,0,0,1⟩ ⟨0,-6,-1,0⟩ rfl rfl (c9_1_m1_1 true) (c9_1_1_1 true)

private theorem c10_1_0_3 (s : Bool) :
    flight 10 (basis s) ⟨1,0,3⟩ = (if s then ⟨0,-1,1,0⟩ else ⟨-3,0,0,3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,0,3⟩ ⟨1,-1,3⟩ ⟨1,1,3⟩ ⟨-2,0,0,1⟩ ⟨0,2,-1,0⟩ rfl rfl (c9_1_m1_3 false) (c9_1_1_3 false)
  | true => exact explicitParents 9 true ⟨1,0,3⟩ ⟨1,-1,3⟩ ⟨1,1,3⟩ ⟨0,2,-3,0⟩ ⟨-2,0,0,3⟩ rfl rfl (c9_1_m1_3 true) (c9_1_1_3 true)

private theorem c10_1_0_5 (s : Bool) :
    flight 10 (basis s) ⟨1,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,0,5⟩ ⟨1,-1,5⟩ ⟨1,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_m1_5 false) (c9_1_1_5 false)
  | true => exact explicitParents 9 true ⟨1,0,5⟩ ⟨1,-1,5⟩ ⟨1,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_m1_5 true) (c9_1_1_5 true)

private theorem c10_1_2_m1 (s : Bool) :
    flight 10 (basis s) ⟨1,2,-1⟩ = (if s then ⟨7,0,0,1⟩ else ⟨0,5,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,2,-1⟩ ⟨1,1,-1⟩ ⟨1,3,-1⟩ ⟨0,2,3,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c9_1_1_m1 false) (c9_1_3_m1 false)
  | true => exact explicitParents 9 true ⟨1,2,-1⟩ ⟨1,1,-1⟩ ⟨1,3,-1⟩ ⟨6,0,0,-1⟩ ⟨0,2,1,0⟩ rfl rfl (c9_1_1_m1 true) (c9_1_3_m1 true)

private theorem c10_1_2_1 (s : Bool) :
    flight 10 (basis s) ⟨1,2,1⟩ = (if s then ⟨0,-7,-1,0⟩ else ⟨5,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,2,1⟩ ⟨1,1,1⟩ ⟨1,3,1⟩ ⟨2,0,0,-3⟩ ⟨0,-2,-1,0⟩ rfl rfl (c9_1_1_1 false) (c9_1_3_1 false)
  | true => exact explicitParents 9 true ⟨1,2,1⟩ ⟨1,1,1⟩ ⟨1,3,1⟩ ⟨0,-6,-1,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c9_1_1_1 true) (c9_1_3_1 true)

private theorem c10_1_2_3 (s : Bool) :
    flight 10 (basis s) ⟨1,2,3⟩ = (if s then ⟨-5,0,0,1⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,2,3⟩ ⟨1,1,3⟩ ⟨1,3,3⟩ ⟨0,2,-1,0⟩ ⟨-2,0,0,1⟩ rfl rfl (c9_1_1_3 false) (c9_1_3_3 false)
  | true => exact explicitParents 9 true ⟨1,2,3⟩ ⟨1,1,3⟩ ⟨1,3,3⟩ ⟨-2,0,0,3⟩ ⟨0,2,1,0⟩ rfl rfl (c9_1_1_3 true) (c9_1_3_3 true)

private theorem c10_1_2_5 (s : Bool) :
    flight 10 (basis s) ⟨1,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨1,2,5⟩ ⟨1,1,5⟩ ⟨1,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_1_5 false) (c9_1_3_5 false)
  | true => exact explicitParents 9 true ⟨1,2,5⟩ ⟨1,1,5⟩ ⟨1,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_1_1_5 true) (c9_1_3_5 true)

private theorem c10_3_m2_m1 (s : Bool) :
    flight 10 (basis s) ⟨3,-2,-1⟩ = (if s then ⟨0,3,-3,0⟩ else ⟨3,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,-2,-1⟩ ⟨3,-3,-1⟩ ⟨3,-1,-1⟩ ⟨3,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c9_3_m3_m1 false) (c9_3_m1_m1 false)
  | true => exact explicitParents 9 true ⟨3,-2,-1⟩ ⟨3,-3,-1⟩ ⟨3,-1,-1⟩ ⟨0,3,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c9_3_m3_m1 true) (c9_3_m1_m1 true)

private theorem c10_3_m2_1 (s : Bool) :
    flight 10 (basis s) ⟨3,-2,1⟩ = (if s then ⟨-3,0,0,3⟩ else ⟨0,3,1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,-2,1⟩ ⟨3,-3,1⟩ ⟨3,-1,1⟩ ⟨0,3,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c9_3_m3_1 false) (c9_3_m1_1 false)
  | true => exact explicitParents 9 true ⟨3,-2,1⟩ ⟨3,-3,1⟩ ⟨3,-1,1⟩ ⟨-3,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c9_3_m3_1 true) (c9_3_m1_1 true)

private theorem c10_3_m2_3 (s : Bool) :
    flight 10 (basis s) ⟨3,-2,3⟩ = (if s then ⟨0,-1,-3,0⟩ else ⟨-1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,-2,3⟩ ⟨3,-3,3⟩ ⟨3,-1,3⟩ ⟨-1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c9_3_m3_3 false) (c9_3_m1_3 false)
  | true => exact explicitParents 9 true ⟨3,-2,3⟩ ⟨3,-3,3⟩ ⟨3,-1,3⟩ ⟨0,-1,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c9_3_m3_3 true) (c9_3_m1_3 true)

private theorem c10_3_m2_5 (s : Bool) :
    flight 10 (basis s) ⟨3,-2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,-2,5⟩ ⟨3,-3,5⟩ ⟨3,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_m3_5 false) (c9_3_m1_5 false)
  | true => exact explicitParents 9 true ⟨3,-2,5⟩ ⟨3,-3,5⟩ ⟨3,-1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_m3_5 true) (c9_3_m1_5 true)

private theorem c10_3_0_m1 (s : Bool) :
    flight 10 (basis s) ⟨3,0,-1⟩ = (if s then ⟨-3,0,0,3⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,0,-1⟩ ⟨3,-1,-1⟩ ⟨3,1,-1⟩ ⟨0,1,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c9_3_m1_m1 false) (c9_3_1_m1 false)
  | true => exact explicitParents 9 true ⟨3,0,-1⟩ ⟨3,-1,-1⟩ ⟨3,1,-1⟩ ⟨-3,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c9_3_m1_m1 true) (c9_3_1_m1 true)

private theorem c10_3_0_1 (s : Bool) :
    flight 10 (basis s) ⟨3,0,1⟩ = (if s then ⟨0,3,-3,0⟩ else ⟨1,0,0,-1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,0,1⟩ ⟨3,-1,1⟩ ⟨3,1,1⟩ ⟨1,0,0,0⟩ ⟨0,-1,0,0⟩ rfl rfl (c9_3_m1_1 false) (c9_3_1_1 false)
  | true => exact explicitParents 9 true ⟨3,0,1⟩ ⟨3,-1,1⟩ ⟨3,1,1⟩ ⟨0,3,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c9_3_m1_1 true) (c9_3_1_1 true)

private theorem c10_3_0_3 (s : Bool) :
    flight 10 (basis s) ⟨3,0,3⟩ = (if s then ⟨-3,0,0,3⟩ else ⟨0,1,-1,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,0,3⟩ ⟨3,-1,3⟩ ⟨3,1,3⟩ ⟨0,1,0,0⟩ ⟨-1,0,0,0⟩ rfl rfl (c9_3_m1_3 false) (c9_3_1_3 false)
  | true => exact explicitParents 9 true ⟨3,0,3⟩ ⟨3,-1,3⟩ ⟨3,1,3⟩ ⟨-3,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c9_3_m1_3 true) (c9_3_1_3 true)

private theorem c10_3_0_5 (s : Bool) :
    flight 10 (basis s) ⟨3,0,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,0,5⟩ ⟨3,-1,5⟩ ⟨3,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_m1_5 false) (c9_3_1_5 false)
  | true => exact explicitParents 9 true ⟨3,0,5⟩ ⟨3,-1,5⟩ ⟨3,1,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_m1_5 true) (c9_3_1_5 true)

private theorem c10_3_2_m1 (s : Bool) :
    flight 10 (basis s) ⟨3,2,-1⟩ = (if s then ⟨0,3,-3,0⟩ else ⟨-1,0,0,-3⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,2,-1⟩ ⟨3,1,-1⟩ ⟨3,3,-1⟩ ⟨-1,0,0,0⟩ ⟨0,-3,0,0⟩ rfl rfl (c9_3_1_m1 false) (c9_3_3_m1 false)
  | true => exact explicitParents 9 true ⟨3,2,-1⟩ ⟨3,1,-1⟩ ⟨3,3,-1⟩ ⟨0,3,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c9_3_1_m1 true) (c9_3_3_m1 true)

private theorem c10_3_2_1 (s : Bool) :
    flight 10 (basis s) ⟨3,2,1⟩ = (if s then ⟨-3,0,0,3⟩ else ⟨0,-1,-3,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,2,1⟩ ⟨3,1,1⟩ ⟨3,3,1⟩ ⟨0,-1,0,0⟩ ⟨-3,0,0,0⟩ rfl rfl (c9_3_1_1 false) (c9_3_3_1 false)
  | true => exact explicitParents 9 true ⟨3,2,1⟩ ⟨3,1,1⟩ ⟨3,3,1⟩ ⟨-3,0,0,0⟩ ⟨0,3,0,0⟩ rfl rfl (c9_3_1_1 true) (c9_3_3_1 true)

private theorem c10_3_2_3 (s : Bool) :
    flight 10 (basis s) ⟨3,2,3⟩ = (if s then ⟨0,3,1,0⟩ else ⟨-1,0,0,1⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,2,3⟩ ⟨3,1,3⟩ ⟨3,3,3⟩ ⟨-1,0,0,0⟩ ⟨0,1,0,0⟩ rfl rfl (c9_3_1_3 false) (c9_3_3_3 false)
  | true => exact explicitParents 9 true ⟨3,2,3⟩ ⟨3,1,3⟩ ⟨3,3,3⟩ ⟨0,3,0,0⟩ ⟨1,0,0,0⟩ rfl rfl (c9_3_1_3 true) (c9_3_3_3 true)

private theorem c10_3_2_5 (s : Bool) :
    flight 10 (basis s) ⟨3,2,5⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 9 false ⟨3,2,5⟩ ⟨3,1,5⟩ ⟨3,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_1_5 false) (c9_3_3_5 false)
  | true => exact explicitParents 9 true ⟨3,2,5⟩ ⟨3,1,5⟩ ⟨3,3,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c9_3_1_5 true) (c9_3_3_5 true)

private theorem c11_m3_m2_0 (s : Bool) :
    flight 11 (basis s) ⟨-3,-2,0⟩ = (if s then ⟨2,0,0,-2⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,-2,0⟩ ⟨-3,-2,-1⟩ ⟨-3,-2,1⟩ ⟨0,-3,3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_m3_m2_m1 false) (c10_m3_m2_1 false)
  | true => exact explicitParents 10 true ⟨-3,-2,0⟩ ⟨-3,-2,-1⟩ ⟨-3,-2,1⟩ ⟨3,0,0,1⟩ ⟨0,-3,-1,0⟩ rfl rfl (c10_m3_m2_m1 true) (c10_m3_m2_1 true)

private theorem c11_m3_m2_2 (s : Bool) :
    flight 11 (basis s) ⟨-3,-2,2⟩ = (if s then ⟨0,-4,0,0⟩ else ⟨-6,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,-2,2⟩ ⟨-3,-2,1⟩ ⟨-3,-2,3⟩ ⟨-3,0,0,3⟩ ⟨0,1,3,0⟩ rfl rfl (c10_m3_m2_1 false) (c10_m3_m2_3 false)
  | true => exact explicitParents 10 true ⟨-3,-2,2⟩ ⟨-3,-2,1⟩ ⟨-3,-2,3⟩ ⟨0,-3,-1,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c10_m3_m2_1 true) (c10_m3_m2_3 true)

private theorem c11_m3_m2_4 (s : Bool) :
    flight 11 (basis s) ⟨-3,-2,4⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,-2,4⟩ ⟨-3,-2,3⟩ ⟨-3,-2,5⟩ ⟨0,1,3,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_m2_3 false) (c10_m3_m2_5 false)
  | true => exact explicitParents 10 true ⟨-3,-2,4⟩ ⟨-3,-2,3⟩ ⟨-3,-2,5⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_m2_3 true) (c10_m3_m2_5 true)

private theorem c11_m3_0_0 (s : Bool) :
    flight 11 (basis s) ⟨-3,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨-6,0,0,-6⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,0,0⟩ ⟨-3,0,-1⟩ ⟨-3,0,1⟩ ⟨-3,0,0,3⟩ ⟨0,-3,3,0⟩ rfl rfl (c10_m3_0_m1 false) (c10_m3_0_1 false)
  | true => exact explicitParents 10 true ⟨-3,0,0⟩ ⟨-3,0,-1⟩ ⟨-3,0,1⟩ ⟨0,-1,1,0⟩ ⟨1,0,0,-1⟩ rfl rfl (c10_m3_0_m1 true) (c10_m3_0_1 true)

private theorem c11_m3_0_2 (s : Bool) :
    flight 11 (basis s) ⟨-3,0,2⟩ = (if s then ⟨2,0,0,-2⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,0,2⟩ ⟨-3,0,1⟩ ⟨-3,0,3⟩ ⟨0,-3,3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_m3_0_1 false) (c10_m3_0_3 false)
  | true => exact explicitParents 10 true ⟨-3,0,2⟩ ⟨-3,0,1⟩ ⟨-3,0,3⟩ ⟨1,0,0,-1⟩ ⟨0,-1,1,0⟩ rfl rfl (c10_m3_0_1 true) (c10_m3_0_3 true)

private theorem c11_m3_0_4 (s : Bool) :
    flight 11 (basis s) ⟨-3,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,0,4⟩ ⟨-3,0,3⟩ ⟨-3,0,5⟩ ⟨-3,0,0,3⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_0_3 false) (c10_m3_0_5 false)
  | true => exact explicitParents 10 true ⟨-3,0,4⟩ ⟨-3,0,3⟩ ⟨-3,0,5⟩ ⟨0,-1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_0_3 true) (c10_m3_0_5 true)

private theorem c11_m3_2_0 (s : Bool) :
    flight 11 (basis s) ⟨-3,2,0⟩ = (if s then ⟨2,0,0,-2⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,2,0⟩ ⟨-3,2,-1⟩ ⟨-3,2,1⟩ ⟨0,-3,3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_m3_2_m1 false) (c10_m3_2_1 false)
  | true => exact explicitParents 10 true ⟨-3,2,0⟩ ⟨-3,2,-1⟩ ⟨-3,2,1⟩ ⟨-1,0,0,-3⟩ ⟨0,1,3,0⟩ rfl rfl (c10_m3_2_m1 true) (c10_m3_2_1 true)

private theorem c11_m3_2_2 (s : Bool) :
    flight 11 (basis s) ⟨-3,2,2⟩ = (if s then ⟨0,4,0,0⟩ else ⟨-6,0,0,-2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,2,2⟩ ⟨-3,2,1⟩ ⟨-3,2,3⟩ ⟨-3,0,0,3⟩ ⟨0,-3,-1,0⟩ rfl rfl (c10_m3_2_1 false) (c10_m3_2_3 false)
  | true => exact explicitParents 10 true ⟨-3,2,2⟩ ⟨-3,2,1⟩ ⟨-3,2,3⟩ ⟨0,1,3,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c10_m3_2_1 true) (c10_m3_2_3 true)

private theorem c11_m3_2_4 (s : Bool) :
    flight 11 (basis s) ⟨-3,2,4⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,-4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-3,2,4⟩ ⟨-3,2,3⟩ ⟨-3,2,5⟩ ⟨0,-3,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_2_3 false) (c10_m3_2_5 false)
  | true => exact explicitParents 10 true ⟨-3,2,4⟩ ⟨-3,2,3⟩ ⟨-3,2,5⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m3_2_3 true) (c10_m3_2_5 true)

private theorem c11_m1_m2_0 (s : Bool) :
    flight 11 (basis s) ⟨-1,-2,0⟩ = (if s then ⟨0,4,-4,0⟩ else ⟨6,0,0,6⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩ ⟨-1,0,0,-7⟩ ⟨0,-1,-7,0⟩ rfl rfl (c10_m1_m2_m1 false) (c10_m1_m2_1 false)
  | true => exact explicitParents 10 true ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩ ⟨0,-1,5,0⟩ ⟨1,0,0,-5⟩ rfl rfl (c10_m1_m2_m1 true) (c10_m1_m2_1 true)

private theorem c11_m1_m2_2 (s : Bool) :
    flight 11 (basis s) ⟨-1,-2,2⟩ = (if s then ⟨6,0,0,-2⟩ else ⟨0,-8,4,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,-2,2⟩ ⟨-1,-2,1⟩ ⟨-1,-2,3⟩ ⟨0,-1,-7,0⟩ ⟨-1,0,0,5⟩ rfl rfl (c10_m1_m2_1 false) (c10_m1_m2_3 false)
  | true => exact explicitParents 10 true ⟨-1,-2,2⟩ ⟨-1,-2,1⟩ ⟨-1,-2,3⟩ ⟨1,0,0,-5⟩ ⟨0,-1,1,0⟩ rfl rfl (c10_m1_m2_1 true) (c10_m1_m2_3 true)

private theorem c11_m1_m2_4 (s : Bool) :
    flight 11 (basis s) ⟨-1,-2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,-2,4⟩ ⟨-1,-2,3⟩ ⟨-1,-2,5⟩ ⟨-1,0,0,5⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_m2_3 false) (c10_m1_m2_5 false)
  | true => exact explicitParents 10 true ⟨-1,-2,4⟩ ⟨-1,-2,3⟩ ⟨-1,-2,5⟩ ⟨0,-1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_m2_3 true) (c10_m1_m2_5 true)

private theorem c11_m1_0_0 (s : Bool) :
    flight 11 (basis s) ⟨-1,0,0⟩ = (if s then ⟨2,0,0,-2⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩ ⟨0,5,-5,0⟩ ⟨5,0,0,-5⟩ rfl rfl (c10_m1_0_m1 false) (c10_m1_0_1 false)
  | true => exact explicitParents 10 true ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩ ⟨1,0,0,-1⟩ ⟨0,-1,1,0⟩ rfl rfl (c10_m1_0_m1 true) (c10_m1_0_1 true)

private theorem c11_m1_0_2 (s : Bool) :
    flight 11 (basis s) ⟨-1,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨10,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨5,0,0,-5⟩ ⟨0,1,-1,0⟩ rfl rfl (c10_m1_0_1 false) (c10_m1_0_3 false)
  | true => exact explicitParents 10 true ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨0,-1,1,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_m1_0_1 true) (c10_m1_0_3 true)

private theorem c11_m1_0_4 (s : Bool) :
    flight 11 (basis s) ⟨-1,0,4⟩ = (if s then ⟨-6,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,0,4⟩ ⟨-1,0,3⟩ ⟨-1,0,5⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_0_3 false) (c10_m1_0_5 false)
  | true => exact explicitParents 10 true ⟨-1,0,4⟩ ⟨-1,0,3⟩ ⟨-1,0,5⟩ ⟨-3,0,0,3⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_0_3 true) (c10_m1_0_5 true)

private theorem c11_m1_2_0 (s : Bool) :
    flight 11 (basis s) ⟨-1,2,0⟩ = (if s then ⟨0,-4,4,0⟩ else ⟨6,0,0,6⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩ ⟨7,0,0,1⟩ ⟨0,7,1,0⟩ rfl rfl (c10_m1_2_m1 false) (c10_m1_2_1 false)
  | true => exact explicitParents 10 true ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩ ⟨0,-5,1,0⟩ ⟨5,0,0,-1⟩ rfl rfl (c10_m1_2_m1 true) (c10_m1_2_1 true)

private theorem c11_m1_2_2 (s : Bool) :
    flight 11 (basis s) ⟨-1,2,2⟩ = (if s then ⟨6,0,0,-2⟩ else ⟨0,8,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,2,2⟩ ⟨-1,2,1⟩ ⟨-1,2,3⟩ ⟨0,7,1,0⟩ ⟨-5,0,0,1⟩ rfl rfl (c10_m1_2_1 false) (c10_m1_2_3 false)
  | true => exact explicitParents 10 true ⟨-1,2,2⟩ ⟨-1,2,1⟩ ⟨-1,2,3⟩ ⟨5,0,0,-1⟩ ⟨0,-1,1,0⟩ rfl rfl (c10_m1_2_1 true) (c10_m1_2_3 true)

private theorem c11_m1_2_4 (s : Bool) :
    flight 11 (basis s) ⟨-1,2,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨-1,2,4⟩ ⟨-1,2,3⟩ ⟨-1,2,5⟩ ⟨-5,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_2_3 false) (c10_m1_2_5 false)
  | true => exact explicitParents 10 true ⟨-1,2,4⟩ ⟨-1,2,3⟩ ⟨-1,2,5⟩ ⟨0,-1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_m1_2_3 true) (c10_m1_2_5 true)

private theorem c11_1_m2_0 (s : Bool) :
    flight 11 (basis s) ⟨1,-2,0⟩ = (if s then ⟨6,0,0,-6⟩ else ⟨0,-4,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩ ⟨0,1,-5,0⟩ ⟨1,0,0,-5⟩ rfl rfl (c10_1_m2_m1 false) (c10_1_m2_1 false)
  | true => exact explicitParents 10 true ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩ ⟨-1,0,0,-7⟩ ⟨0,1,7,0⟩ rfl rfl (c10_1_m2_m1 true) (c10_1_m2_1 true)

private theorem c11_1_m2_2 (s : Bool) :
    flight 11 (basis s) ⟨1,-2,2⟩ = (if s then ⟨0,8,4,0⟩ else ⟨6,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,-2,2⟩ ⟨1,-2,1⟩ ⟨1,-2,3⟩ ⟨1,0,0,-5⟩ ⟨0,1,-1,0⟩ rfl rfl (c10_1_m2_1 false) (c10_1_m2_3 false)
  | true => exact explicitParents 10 true ⟨1,-2,2⟩ ⟨1,-2,1⟩ ⟨1,-2,3⟩ ⟨0,1,7,0⟩ ⟨-1,0,0,5⟩ rfl rfl (c10_1_m2_1 true) (c10_1_m2_3 true)

private theorem c11_1_m2_4 (s : Bool) :
    flight 11 (basis s) ⟨1,-2,4⟩ = (if s then ⟨-6,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,-2,4⟩ ⟨1,-2,3⟩ ⟨1,-2,5⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_m2_3 false) (c10_1_m2_5 false)
  | true => exact explicitParents 10 true ⟨1,-2,4⟩ ⟨1,-2,3⟩ ⟨1,-2,5⟩ ⟨-1,0,0,5⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_m2_3 true) (c10_1_m2_5 true)

private theorem c11_1_0_0 (s : Bool) :
    flight 11 (basis s) ⟨1,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨2,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩ ⟨1,0,0,-1⟩ ⟨0,1,-1,0⟩ rfl rfl (c10_1_0_m1 false) (c10_1_0_1 false)
  | true => exact explicitParents 10 true ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩ ⟨0,-5,5,0⟩ ⟨5,0,0,-5⟩ rfl rfl (c10_1_0_m1 true) (c10_1_0_1 true)

private theorem c11_1_0_2 (s : Bool) :
    flight 11 (basis s) ⟨1,0,2⟩ = (if s then ⟨10,0,0,-2⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨0,1,-1,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_1_0_1 false) (c10_1_0_3 false)
  | true => exact explicitParents 10 true ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨5,0,0,-5⟩ ⟨0,-1,1,0⟩ rfl rfl (c10_1_0_1 true) (c10_1_0_3 true)

private theorem c11_1_0_4 (s : Bool) :
    flight 11 (basis s) ⟨1,0,4⟩ = (if s then ⟨0,0,0,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,0,4⟩ ⟨1,0,3⟩ ⟨1,0,5⟩ ⟨-3,0,0,3⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_0_3 false) (c10_1_0_5 false)
  | true => exact explicitParents 10 true ⟨1,0,4⟩ ⟨1,0,3⟩ ⟨1,0,5⟩ ⟨0,-1,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_0_3 true) (c10_1_0_5 true)

private theorem c11_1_2_0 (s : Bool) :
    flight 11 (basis s) ⟨1,2,0⟩ = (if s then ⟨6,0,0,-6⟩ else ⟨0,4,4,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩ ⟨0,5,-1,0⟩ ⟨5,0,0,-1⟩ rfl rfl (c10_1_2_m1 false) (c10_1_2_1 false)
  | true => exact explicitParents 10 true ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩ ⟨7,0,0,1⟩ ⟨0,-7,-1,0⟩ rfl rfl (c10_1_2_m1 true) (c10_1_2_1 true)

private theorem c11_1_2_2 (s : Bool) :
    flight 11 (basis s) ⟨1,2,2⟩ = (if s then ⟨0,-8,-4,0⟩ else ⟨6,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,2,2⟩ ⟨1,2,1⟩ ⟨1,2,3⟩ ⟨5,0,0,-1⟩ ⟨0,1,-1,0⟩ rfl rfl (c10_1_2_1 false) (c10_1_2_3 false)
  | true => exact explicitParents 10 true ⟨1,2,2⟩ ⟨1,2,1⟩ ⟨1,2,3⟩ ⟨0,-7,-1,0⟩ ⟨-5,0,0,1⟩ rfl rfl (c10_1_2_1 true) (c10_1_2_3 true)

private theorem c11_1_2_4 (s : Bool) :
    flight 11 (basis s) ⟨1,2,4⟩ = (if s then ⟨-6,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨1,2,4⟩ ⟨1,2,3⟩ ⟨1,2,5⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_2_3 false) (c10_1_2_5 false)
  | true => exact explicitParents 10 true ⟨1,2,4⟩ ⟨1,2,3⟩ ⟨1,2,5⟩ ⟨-5,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_1_2_3 true) (c10_1_2_5 true)

private theorem c11_3_m2_0 (s : Bool) :
    flight 11 (basis s) ⟨3,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨2,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,-2,0⟩ ⟨3,-2,-1⟩ ⟨3,-2,1⟩ ⟨3,0,0,1⟩ ⟨0,3,1,0⟩ rfl rfl (c10_3_m2_m1 false) (c10_3_m2_1 false)
  | true => exact explicitParents 10 true ⟨3,-2,0⟩ ⟨3,-2,-1⟩ ⟨3,-2,1⟩ ⟨0,3,-3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_3_m2_m1 true) (c10_3_m2_1 true)

private theorem c11_3_m2_2 (s : Bool) :
    flight 11 (basis s) ⟨3,-2,2⟩ = (if s then ⟨-6,0,0,2⟩ else ⟨0,4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,-2,2⟩ ⟨3,-2,1⟩ ⟨3,-2,3⟩ ⟨0,3,1,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c10_3_m2_1 false) (c10_3_m2_3 false)
  | true => exact explicitParents 10 true ⟨3,-2,2⟩ ⟨3,-2,1⟩ ⟨3,-2,3⟩ ⟨-3,0,0,3⟩ ⟨0,-1,-3,0⟩ rfl rfl (c10_3_m2_1 true) (c10_3_m2_3 true)

private theorem c11_3_m2_4 (s : Bool) :
    flight 11 (basis s) ⟨3,-2,4⟩ = (if s then ⟨0,-4,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,-2,4⟩ ⟨3,-2,3⟩ ⟨3,-2,5⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_m2_3 false) (c10_3_m2_5 false)
  | true => exact explicitParents 10 true ⟨3,-2,4⟩ ⟨3,-2,3⟩ ⟨3,-2,5⟩ ⟨0,-1,-3,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_m2_3 true) (c10_3_m2_5 true)

private theorem c11_3_0_0 (s : Bool) :
    flight 11 (basis s) ⟨3,0,0⟩ = (if s then ⟨-6,0,0,6⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,0,0⟩ ⟨3,0,-1⟩ ⟨3,0,1⟩ ⟨0,1,-1,0⟩ ⟨1,0,0,-1⟩ rfl rfl (c10_3_0_m1 false) (c10_3_0_1 false)
  | true => exact explicitParents 10 true ⟨3,0,0⟩ ⟨3,0,-1⟩ ⟨3,0,1⟩ ⟨-3,0,0,3⟩ ⟨0,3,-3,0⟩ rfl rfl (c10_3_0_m1 true) (c10_3_0_1 true)

private theorem c11_3_0_2 (s : Bool) :
    flight 11 (basis s) ⟨3,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨2,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,0,2⟩ ⟨3,0,1⟩ ⟨3,0,3⟩ ⟨1,0,0,-1⟩ ⟨0,1,-1,0⟩ rfl rfl (c10_3_0_1 false) (c10_3_0_3 false)
  | true => exact explicitParents 10 true ⟨3,0,2⟩ ⟨3,0,1⟩ ⟨3,0,3⟩ ⟨0,3,-3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_3_0_1 true) (c10_3_0_3 true)

private theorem c11_3_0_4 (s : Bool) :
    flight 11 (basis s) ⟨3,0,4⟩ = (if s then ⟨-6,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,0,4⟩ ⟨3,0,3⟩ ⟨3,0,5⟩ ⟨0,1,-1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_0_3 false) (c10_3_0_5 false)
  | true => exact explicitParents 10 true ⟨3,0,4⟩ ⟨3,0,3⟩ ⟨3,0,5⟩ ⟨-3,0,0,3⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_0_3 true) (c10_3_0_5 true)

private theorem c11_3_2_0 (s : Bool) :
    flight 11 (basis s) ⟨3,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨2,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,2,0⟩ ⟨3,2,-1⟩ ⟨3,2,1⟩ ⟨-1,0,0,-3⟩ ⟨0,-1,-3,0⟩ rfl rfl (c10_3_2_m1 false) (c10_3_2_1 false)
  | true => exact explicitParents 10 true ⟨3,2,0⟩ ⟨3,2,-1⟩ ⟨3,2,1⟩ ⟨0,3,-3,0⟩ ⟨-3,0,0,3⟩ rfl rfl (c10_3_2_m1 true) (c10_3_2_1 true)

private theorem c11_3_2_2 (s : Bool) :
    flight 11 (basis s) ⟨3,2,2⟩ = (if s then ⟨-6,0,0,2⟩ else ⟨0,-4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,2,2⟩ ⟨3,2,1⟩ ⟨3,2,3⟩ ⟨0,-1,-3,0⟩ ⟨-1,0,0,1⟩ rfl rfl (c10_3_2_1 false) (c10_3_2_3 false)
  | true => exact explicitParents 10 true ⟨3,2,2⟩ ⟨3,2,1⟩ ⟨3,2,3⟩ ⟨-3,0,0,3⟩ ⟨0,3,1,0⟩ rfl rfl (c10_3_2_1 true) (c10_3_2_3 true)

private theorem c11_3_2_4 (s : Bool) :
    flight 11 (basis s) ⟨3,2,4⟩ = (if s then ⟨0,4,0,0⟩ else ⟨-2,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 10 false ⟨3,2,4⟩ ⟨3,2,3⟩ ⟨3,2,5⟩ ⟨-1,0,0,1⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_2_3 false) (c10_3_2_5 false)
  | true => exact explicitParents 10 true ⟨3,2,4⟩ ⟨3,2,3⟩ ⟨3,2,5⟩ ⟨0,3,1,0⟩ ⟨0,0,0,0⟩ rfl rfl (c10_3_2_3 true) (c10_3_2_5 true)

private theorem c12_m2_m2_0 (s : Bool) :
    flight 12 (basis s) ⟨-2,-2,0⟩ = (if s then ⟨4,0,0,8⟩ else ⟨0,0,12,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩ ⟨0,0,0,0⟩ ⟨6,0,0,6⟩ rfl rfl (c11_m3_m2_0 false) (c11_m1_m2_0 false)
  | true => exact explicitParents 11 true ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩ ⟨2,0,0,-2⟩ ⟨0,4,-4,0⟩ rfl rfl (c11_m3_m2_0 true) (c11_m1_m2_0 true)

private theorem c12_m2_m2_2 (s : Bool) :
    flight 12 (basis s) ⟨-2,-2,2⟩ = (if s then ⟨0,-4,4,0⟩ else ⟨-4,0,0,-12⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,-2,2⟩ ⟨-3,-2,2⟩ ⟨-1,-2,2⟩ ⟨-6,0,0,-2⟩ ⟨0,-8,4,0⟩ rfl rfl (c11_m3_m2_2 false) (c11_m1_m2_2 false)
  | true => exact explicitParents 11 true ⟨-2,-2,2⟩ ⟨-3,-2,2⟩ ⟨-1,-2,2⟩ ⟨0,-4,0,0⟩ ⟨6,0,0,-2⟩ rfl rfl (c11_m3_m2_2 true) (c11_m1_m2_2 true)

private theorem c12_m2_m2_4 (s : Bool) :
    flight 12 (basis s) ⟨-2,-2,4⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,4,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,-2,4⟩ ⟨-3,-2,4⟩ ⟨-1,-2,4⟩ ⟨0,4,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m3_m2_4 false) (c11_m1_m2_4 false)
  | true => exact explicitParents 11 true ⟨-2,-2,4⟩ ⟨-3,-2,4⟩ ⟨-1,-2,4⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m3_m2_4 true) (c11_m1_m2_4 true)

private theorem c12_m2_0_0 (s : Bool) :
    flight 12 (basis s) ⟨-2,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩ ⟨-6,0,0,-6⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m3_0_0 false) (c11_m1_0_0 false)
  | true => exact explicitParents 11 true ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩ ⟨0,0,0,0⟩ ⟨2,0,0,-2⟩ rfl rfl (c11_m3_0_0 true) (c11_m1_0_0 true)

private theorem c12_m2_0_2 (s : Bool) :
    flight 12 (basis s) ⟨-2,0,2⟩ = (if s then ⟨4,0,0,0⟩ else ⟨0,0,12,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,0,2⟩ ⟨-3,0,2⟩ ⟨-1,0,2⟩ ⟨0,0,0,0⟩ ⟨10,0,0,2⟩ rfl rfl (c11_m3_0_2 false) (c11_m1_0_2 false)
  | true => exact explicitParents 11 true ⟨-2,0,2⟩ ⟨-3,0,2⟩ ⟨-1,0,2⟩ ⟨2,0,0,-2⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m3_0_2 true) (c11_m1_0_2 true)

private theorem c12_m2_0_4 (s : Bool) :
    flight 12 (basis s) ⟨-2,0,4⟩ = (if s then ⟨0,0,-6,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,0,4⟩ ⟨-3,0,4⟩ ⟨-1,0,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m3_0_4 false) (c11_m1_0_4 false)
  | true => exact explicitParents 11 true ⟨-2,0,4⟩ ⟨-3,0,4⟩ ⟨-1,0,4⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m3_0_4 true) (c11_m1_0_4 true)

private theorem c12_m2_2_0 (s : Bool) :
    flight 12 (basis s) ⟨-2,2,0⟩ = (if s then ⟨4,0,0,-8⟩ else ⟨0,0,12,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,2,0⟩ ⟨-3,2,0⟩ ⟨-1,2,0⟩ ⟨0,0,0,0⟩ ⟨6,0,0,6⟩ rfl rfl (c11_m3_2_0 false) (c11_m1_2_0 false)
  | true => exact explicitParents 11 true ⟨-2,2,0⟩ ⟨-3,2,0⟩ ⟨-1,2,0⟩ ⟨2,0,0,-2⟩ ⟨0,-4,4,0⟩ rfl rfl (c11_m3_2_0 true) (c11_m1_2_0 true)

private theorem c12_m2_2_2 (s : Bool) :
    flight 12 (basis s) ⟨-2,2,2⟩ = (if s then ⟨0,4,4,0⟩ else ⟨-4,0,0,12⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,2,2⟩ ⟨-3,2,2⟩ ⟨-1,2,2⟩ ⟨-6,0,0,-2⟩ ⟨0,8,-4,0⟩ rfl rfl (c11_m3_2_2 false) (c11_m1_2_2 false)
  | true => exact explicitParents 11 true ⟨-2,2,2⟩ ⟨-3,2,2⟩ ⟨-1,2,2⟩ ⟨0,4,0,0⟩ ⟨6,0,0,-2⟩ rfl rfl (c11_m3_2_2 true) (c11_m1_2_2 true)

private theorem c12_m2_2_4 (s : Bool) :
    flight 12 (basis s) ⟨-2,2,4⟩ = (if s then ⟨-2,0,0,0⟩ else ⟨0,-4,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨-2,2,4⟩ ⟨-3,2,4⟩ ⟨-1,2,4⟩ ⟨0,-4,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m3_2_4 false) (c11_m1_2_4 false)
  | true => exact explicitParents 11 true ⟨-2,2,4⟩ ⟨-3,2,4⟩ ⟨-1,2,4⟩ ⟨-2,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m3_2_4 true) (c11_m1_2_4 true)

private theorem c12_0_m2_0 (s : Bool) :
    flight 12 (basis s) ⟨0,-2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩ ⟨6,0,0,6⟩ ⟨0,-4,-4,0⟩ rfl rfl (c11_m1_m2_0 false) (c11_1_m2_0 false)
  | true => exact explicitParents 11 true ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩ ⟨0,4,-4,0⟩ ⟨6,0,0,-6⟩ rfl rfl (c11_m1_m2_0 true) (c11_1_m2_0 true)

private theorem c12_0_m2_2 (s : Bool) :
    flight 12 (basis s) ⟨0,-2,2⟩ = (if s then ⟨8,0,0,4⟩ else ⟨0,-4,8,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,-2,2⟩ ⟨-1,-2,2⟩ ⟨1,-2,2⟩ ⟨0,-8,4,0⟩ ⟨6,0,0,2⟩ rfl rfl (c11_m1_m2_2 false) (c11_1_m2_2 false)
  | true => exact explicitParents 11 true ⟨0,-2,2⟩ ⟨-1,-2,2⟩ ⟨1,-2,2⟩ ⟨6,0,0,-2⟩ ⟨0,8,4,0⟩ rfl rfl (c11_m1_m2_2 true) (c11_1_m2_2 true)

private theorem c12_0_m2_4 (s : Bool) :
    flight 12 (basis s) ⟨0,-2,4⟩ = (if s then ⟨0,0,-6,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,-2,4⟩ ⟨-1,-2,4⟩ ⟨1,-2,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m1_m2_4 false) (c11_1_m2_4 false)
  | true => exact explicitParents 11 true ⟨0,-2,4⟩ ⟨-1,-2,4⟩ ⟨1,-2,4⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m1_m2_4 true) (c11_1_m2_4 true)

private theorem c12_0_0_0 (s : Bool) :
    flight 12 (basis s) ⟨0,0,0⟩ = (if s then ⟨4,0,0,0⟩ else ⟨0,0,4,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩ ⟨0,0,0,0⟩ ⟨2,0,0,2⟩ rfl rfl (c11_m1_0_0 false) (c11_1_0_0 false)
  | true => exact explicitParents 11 true ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩ ⟨2,0,0,-2⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m1_0_0 true) (c11_1_0_0 true)

private theorem c12_0_0_2 (s : Bool) :
    flight 12 (basis s) ⟨0,0,2⟩ = (if s then ⟨0,0,8,0⟩ else ⟨8,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨10,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m1_0_2 false) (c11_1_0_2 false)
  | true => exact explicitParents 11 true ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨0,0,0,0⟩ ⟨10,0,0,-2⟩ rfl rfl (c11_m1_0_2 true) (c11_1_0_2 true)

private theorem c12_0_0_4 (s : Bool) :
    flight 12 (basis s) ⟨0,0,4⟩ = (if s then ⟨-6,0,0,0⟩ else ⟨0,0,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,0,4⟩ ⟨-1,0,4⟩ ⟨1,0,4⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m1_0_4 false) (c11_1_0_4 false)
  | true => exact explicitParents 11 true ⟨0,0,4⟩ ⟨-1,0,4⟩ ⟨1,0,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m1_0_4 true) (c11_1_0_4 true)

private theorem c12_0_2_0 (s : Bool) :
    flight 12 (basis s) ⟨0,2,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩ ⟨6,0,0,6⟩ ⟨0,4,4,0⟩ rfl rfl (c11_m1_2_0 false) (c11_1_2_0 false)
  | true => exact explicitParents 11 true ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩ ⟨0,-4,4,0⟩ ⟨6,0,0,-6⟩ rfl rfl (c11_m1_2_0 true) (c11_1_2_0 true)

private theorem c12_0_2_2 (s : Bool) :
    flight 12 (basis s) ⟨0,2,2⟩ = (if s then ⟨8,0,0,-4⟩ else ⟨0,4,8,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,2,2⟩ ⟨-1,2,2⟩ ⟨1,2,2⟩ ⟨0,8,-4,0⟩ ⟨6,0,0,2⟩ rfl rfl (c11_m1_2_2 false) (c11_1_2_2 false)
  | true => exact explicitParents 11 true ⟨0,2,2⟩ ⟨-1,2,2⟩ ⟨1,2,2⟩ ⟨6,0,0,-2⟩ ⟨0,-8,-4,0⟩ rfl rfl (c11_m1_2_2 true) (c11_1_2_2 true)

private theorem c12_0_2_4 (s : Bool) :
    flight 12 (basis s) ⟨0,2,4⟩ = (if s then ⟨0,0,-6,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨0,2,4⟩ ⟨-1,2,4⟩ ⟨1,2,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_m1_2_4 false) (c11_1_2_4 false)
  | true => exact explicitParents 11 true ⟨0,2,4⟩ ⟨-1,2,4⟩ ⟨1,2,4⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_m1_2_4 true) (c11_1_2_4 true)

private theorem c12_2_m2_0 (s : Bool) :
    flight 12 (basis s) ⟨2,-2,0⟩ = (if s then ⟨12,0,0,0⟩ else ⟨0,-8,4,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩ ⟨0,-4,-4,0⟩ ⟨2,0,0,2⟩ rfl rfl (c11_1_m2_0 false) (c11_3_m2_0 false)
  | true => exact explicitParents 11 true ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩ ⟨6,0,0,-6⟩ ⟨0,0,0,0⟩ rfl rfl (c11_1_m2_0 true) (c11_3_m2_0 true)

private theorem c12_2_m2_2 (s : Bool) :
    flight 12 (basis s) ⟨2,-2,2⟩ = (if s then ⟨0,12,-4,0⟩ else ⟨4,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,-2,2⟩ ⟨1,-2,2⟩ ⟨3,-2,2⟩ ⟨6,0,0,2⟩ ⟨0,4,0,0⟩ rfl rfl (c11_1_m2_2 false) (c11_3_m2_2 false)
  | true => exact explicitParents 11 true ⟨2,-2,2⟩ ⟨1,-2,2⟩ ⟨3,-2,2⟩ ⟨0,8,4,0⟩ ⟨-6,0,0,2⟩ rfl rfl (c11_1_m2_2 true) (c11_3_m2_2 true)

private theorem c12_2_m2_4 (s : Bool) :
    flight 12 (basis s) ⟨2,-2,4⟩ = (if s then ⟨-6,0,0,-4⟩ else ⟨0,0,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,-2,4⟩ ⟨1,-2,4⟩ ⟨3,-2,4⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c11_1_m2_4 false) (c11_3_m2_4 false)
  | true => exact explicitParents 11 true ⟨2,-2,4⟩ ⟨1,-2,4⟩ ⟨3,-2,4⟩ ⟨-6,0,0,0⟩ ⟨0,-4,0,0⟩ rfl rfl (c11_1_m2_4 true) (c11_3_m2_4 true)

private theorem c12_2_0_0 (s : Bool) :
    flight 12 (basis s) ⟨2,0,0⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩ ⟨2,0,0,2⟩ ⟨0,0,0,0⟩ rfl rfl (c11_1_0_0 false) (c11_3_0_0 false)
  | true => exact explicitParents 11 true ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,6⟩ rfl rfl (c11_1_0_0 true) (c11_3_0_0 true)

private theorem c12_2_0_2 (s : Bool) :
    flight 12 (basis s) ⟨2,0,2⟩ = (if s then ⟨12,0,0,0⟩ else ⟨0,0,4,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,0,2⟩ ⟨1,0,2⟩ ⟨3,0,2⟩ ⟨0,0,0,0⟩ ⟨2,0,0,2⟩ rfl rfl (c11_1_0_2 false) (c11_3_0_2 false)
  | true => exact explicitParents 11 true ⟨2,0,2⟩ ⟨1,0,2⟩ ⟨3,0,2⟩ ⟨10,0,0,-2⟩ ⟨0,0,0,0⟩ rfl rfl (c11_1_0_2 true) (c11_3_0_2 true)

private theorem c12_2_0_4 (s : Bool) :
    flight 12 (basis s) ⟨2,0,4⟩ = (if s then ⟨0,0,-6,0⟩ else ⟨-6,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,0,4⟩ ⟨1,0,4⟩ ⟨3,0,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c11_1_0_4 false) (c11_3_0_4 false)
  | true => exact explicitParents 11 true ⟨2,0,4⟩ ⟨1,0,4⟩ ⟨3,0,4⟩ ⟨0,0,0,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c11_1_0_4 true) (c11_3_0_4 true)

private theorem c12_2_2_0 (s : Bool) :
    flight 12 (basis s) ⟨2,2,0⟩ = (if s then ⟨12,0,0,0⟩ else ⟨0,8,4,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,2,0⟩ ⟨1,2,0⟩ ⟨3,2,0⟩ ⟨0,4,4,0⟩ ⟨2,0,0,2⟩ rfl rfl (c11_1_2_0 false) (c11_3_2_0 false)
  | true => exact explicitParents 11 true ⟨2,2,0⟩ ⟨1,2,0⟩ ⟨3,2,0⟩ ⟨6,0,0,-6⟩ ⟨0,0,0,0⟩ rfl rfl (c11_1_2_0 true) (c11_3_2_0 true)

private theorem c12_2_2_2 (s : Bool) :
    flight 12 (basis s) ⟨2,2,2⟩ = (if s then ⟨0,-12,-4,0⟩ else ⟨4,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,2,2⟩ ⟨1,2,2⟩ ⟨3,2,2⟩ ⟨6,0,0,2⟩ ⟨0,-4,0,0⟩ rfl rfl (c11_1_2_2 false) (c11_3_2_2 false)
  | true => exact explicitParents 11 true ⟨2,2,2⟩ ⟨1,2,2⟩ ⟨3,2,2⟩ ⟨0,-8,-4,0⟩ ⟨-6,0,0,2⟩ rfl rfl (c11_1_2_2 true) (c11_3_2_2 true)

private theorem c12_2_2_4 (s : Bool) :
    flight 12 (basis s) ⟨2,2,4⟩ = (if s then ⟨-6,0,0,4⟩ else ⟨0,0,-2,0⟩) := by
  cases s with
  | false => exact explicitParents 11 false ⟨2,2,4⟩ ⟨1,2,4⟩ ⟨3,2,4⟩ ⟨0,0,0,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c11_1_2_4 false) (c11_3_2_4 false)
  | true => exact explicitParents 11 true ⟨2,2,4⟩ ⟨1,2,4⟩ ⟨3,2,4⟩ ⟨-6,0,0,0⟩ ⟨0,4,0,0⟩ rfl rfl (c11_1_2_4 true) (c11_3_2_4 true)

private theorem c13_m2_m1_0 (s : Bool) :
    flight 13 (basis s) ⟨-2,-1,0⟩ = (if s then ⟨-4,0,0,0⟩ else ⟨0,12,0,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩ ⟨0,0,12,0⟩ ⟨0,0,0,0⟩ rfl rfl (c12_m2_m2_0 false) (c12_m2_0_0 false)
  | true => exact explicitParents 12 true ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩ ⟨4,0,0,8⟩ ⟨0,0,0,0⟩ rfl rfl (c12_m2_m2_0 true) (c12_m2_0_0 true)

private theorem c13_m2_m1_2 (s : Bool) :
    flight 13 (basis s) ⟨-2,-1,2⟩ = (if s then ⟨0,0,4,0⟩ else ⟨8,0,0,-12⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,-1,2⟩ ⟨-2,-2,2⟩ ⟨-2,0,2⟩ ⟨-4,0,0,-12⟩ ⟨0,0,12,0⟩ rfl rfl (c12_m2_m2_2 false) (c12_m2_0_2 false)
  | true => exact explicitParents 12 true ⟨-2,-1,2⟩ ⟨-2,-2,2⟩ ⟨-2,0,2⟩ ⟨0,-4,4,0⟩ ⟨4,0,0,0⟩ rfl rfl (c12_m2_m2_2 true) (c12_m2_0_2 true)

private theorem c13_m2_m1_4 (s : Bool) :
    flight 13 (basis s) ⟨-2,-1,4⟩ = (if s then ⟨-2,0,0,6⟩ else ⟨0,-2,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,-1,4⟩ ⟨-2,-2,4⟩ ⟨-2,0,4⟩ ⟨0,4,-6,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c12_m2_m2_4 false) (c12_m2_0_4 false)
  | true => exact explicitParents 12 true ⟨-2,-1,4⟩ ⟨-2,-2,4⟩ ⟨-2,0,4⟩ ⟨-2,0,0,0⟩ ⟨0,0,-6,0⟩ rfl rfl (c12_m2_m2_4 true) (c12_m2_0_4 true)

private theorem c13_m2_1_0 (s : Bool) :
    flight 13 (basis s) ⟨-2,1,0⟩ = (if s then ⟨0,0,-4,0⟩ else ⟨0,0,0,-12⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,1,0⟩ ⟨-2,0,0⟩ ⟨-2,2,0⟩ ⟨0,0,0,0⟩ ⟨0,0,12,0⟩ rfl rfl (c12_m2_0_0 false) (c12_m2_2_0 false)
  | true => exact explicitParents 12 true ⟨-2,1,0⟩ ⟨-2,0,0⟩ ⟨-2,2,0⟩ ⟨0,0,0,0⟩ ⟨4,0,0,-8⟩ rfl rfl (c12_m2_0_0 true) (c12_m2_2_0 true)

private theorem c13_m2_1_2 (s : Bool) :
    flight 13 (basis s) ⟨-2,1,2⟩ = (if s then ⟨4,0,0,0⟩ else ⟨0,12,8,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,1,2⟩ ⟨-2,0,2⟩ ⟨-2,2,2⟩ ⟨0,0,12,0⟩ ⟨-4,0,0,12⟩ rfl rfl (c12_m2_0_2 false) (c12_m2_2_2 false)
  | true => exact explicitParents 12 true ⟨-2,1,2⟩ ⟨-2,0,2⟩ ⟨-2,2,2⟩ ⟨4,0,0,0⟩ ⟨0,4,4,0⟩ rfl rfl (c12_m2_0_2 true) (c12_m2_2_2 true)

private theorem c13_m2_1_4 (s : Bool) :
    flight 13 (basis s) ⟨-2,1,4⟩ = (if s then ⟨0,-6,-2,0⟩ else ⟨-6,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨-2,1,4⟩ ⟨-2,0,4⟩ ⟨-2,2,4⟩ ⟨-6,0,0,0⟩ ⟨0,-4,-6,0⟩ rfl rfl (c12_m2_0_4 false) (c12_m2_2_4 false)
  | true => exact explicitParents 12 true ⟨-2,1,4⟩ ⟨-2,0,4⟩ ⟨-2,2,4⟩ ⟨0,0,-6,0⟩ ⟨-2,0,0,0⟩ rfl rfl (c12_m2_0_4 true) (c12_m2_2_4 true)

private theorem c13_0_m1_0 (s : Bool) :
    flight 13 (basis s) ⟨0,-1,0⟩ = (if s then ⟨0,0,4,0⟩ else ⟨0,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,4,0⟩ rfl rfl (c12_0_m2_0 false) (c12_0_0_0 false)
  | true => exact explicitParents 12 true ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩ ⟨0,0,0,0⟩ ⟨4,0,0,0⟩ rfl rfl (c12_0_m2_0 true) (c12_0_0_0 true)

private theorem c13_0_m1_2 (s : Bool) :
    flight 13 (basis s) ⟨0,-1,2⟩ = (if s then ⟨4,0,0,-8⟩ else ⟨0,4,8,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,-1,2⟩ ⟨0,-2,2⟩ ⟨0,0,2⟩ ⟨0,-4,8,0⟩ ⟨8,0,0,0⟩ rfl rfl (c12_0_m2_2 false) (c12_0_0_2 false)
  | true => exact explicitParents 12 true ⟨0,-1,2⟩ ⟨0,-2,2⟩ ⟨0,0,2⟩ ⟨8,0,0,4⟩ ⟨0,0,8,0⟩ rfl rfl (c12_0_m2_2 true) (c12_0_0_2 true)

private theorem c13_0_m1_4 (s : Bool) :
    flight 13 (basis s) ⟨0,-1,4⟩ = (if s then ⟨0,-6,-6,0⟩ else ⟨-6,0,0,6⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,-1,4⟩ ⟨0,-2,4⟩ ⟨0,0,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,-6,0⟩ rfl rfl (c12_0_m2_4 false) (c12_0_0_4 false)
  | true => exact explicitParents 12 true ⟨0,-1,4⟩ ⟨0,-2,4⟩ ⟨0,0,4⟩ ⟨0,0,-6,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c12_0_m2_4 true) (c12_0_0_4 true)

private theorem c13_0_1_0 (s : Bool) :
    flight 13 (basis s) ⟨0,1,0⟩ = (if s then ⟨4,0,0,0⟩ else ⟨0,4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩ ⟨0,0,4,0⟩ ⟨0,0,0,0⟩ rfl rfl (c12_0_0_0 false) (c12_0_2_0 false)
  | true => exact explicitParents 12 true ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩ ⟨4,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c12_0_0_0 true) (c12_0_2_0 true)

private theorem c13_0_1_2 (s : Bool) :
    flight 13 (basis s) ⟨0,1,2⟩ = (if s then ⟨0,8,4,0⟩ else ⟨8,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,1,2⟩ ⟨0,0,2⟩ ⟨0,2,2⟩ ⟨8,0,0,0⟩ ⟨0,4,8,0⟩ rfl rfl (c12_0_0_2 false) (c12_0_2_2 false)
  | true => exact explicitParents 12 true ⟨0,1,2⟩ ⟨0,0,2⟩ ⟨0,2,2⟩ ⟨0,0,8,0⟩ ⟨8,0,0,-4⟩ rfl rfl (c12_0_0_2 true) (c12_0_2_2 true)

private theorem c13_0_1_4 (s : Bool) :
    flight 13 (basis s) ⟨0,1,4⟩ = (if s then ⟨-6,0,0,6⟩ else ⟨0,-6,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨0,1,4⟩ ⟨0,0,4⟩ ⟨0,2,4⟩ ⟨0,0,-6,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c12_0_0_4 false) (c12_0_2_4 false)
  | true => exact explicitParents 12 true ⟨0,1,4⟩ ⟨0,0,4⟩ ⟨0,2,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,-6,0⟩ rfl rfl (c12_0_0_4 true) (c12_0_2_4 true)

private theorem c13_2_m1_0 (s : Bool) :
    flight 13 (basis s) ⟨2,-1,0⟩ = (if s then ⟨12,0,0,0⟩ else ⟨0,-4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩ ⟨0,-8,4,0⟩ ⟨0,0,0,0⟩ rfl rfl (c12_2_m2_0 false) (c12_2_0_0 false)
  | true => exact explicitParents 12 true ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩ ⟨12,0,0,0⟩ ⟨0,0,0,0⟩ rfl rfl (c12_2_m2_0 true) (c12_2_0_0 true)

private theorem c13_2_m1_2 (s : Bool) :
    flight 13 (basis s) ⟨2,-1,2⟩ = (if s then ⟨0,8,12,0⟩ else ⟨0,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,-1,2⟩ ⟨2,-2,2⟩ ⟨2,0,2⟩ ⟨4,0,0,4⟩ ⟨0,0,4,0⟩ rfl rfl (c12_2_m2_2 false) (c12_2_0_2 false)
  | true => exact explicitParents 12 true ⟨2,-1,2⟩ ⟨2,-2,2⟩ ⟨2,0,2⟩ ⟨0,12,-4,0⟩ ⟨12,0,0,0⟩ rfl rfl (c12_2_m2_2 true) (c12_2_0_2 true)

private theorem c13_2_m1_4 (s : Bool) :
    flight 13 (basis s) ⟨2,-1,4⟩ = (if s then ⟨-2,0,0,6⟩ else ⟨0,-2,-6,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,-1,4⟩ ⟨2,-2,4⟩ ⟨2,0,4⟩ ⟨0,0,-2,0⟩ ⟨-6,0,0,0⟩ rfl rfl (c12_2_m2_4 false) (c12_2_0_4 false)
  | true => exact explicitParents 12 true ⟨2,-1,4⟩ ⟨2,-2,4⟩ ⟨2,0,4⟩ ⟨-6,0,0,-4⟩ ⟨0,0,-6,0⟩ rfl rfl (c12_2_m2_4 true) (c12_2_0_4 true)

private theorem c13_2_1_0 (s : Bool) :
    flight 13 (basis s) ⟨2,1,0⟩ = (if s then ⟨0,0,12,0⟩ else ⟨0,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,1,0⟩ ⟨2,0,0⟩ ⟨2,2,0⟩ ⟨0,0,0,0⟩ ⟨0,8,4,0⟩ rfl rfl (c12_2_0_0 false) (c12_2_2_0 false)
  | true => exact explicitParents 12 true ⟨2,1,0⟩ ⟨2,0,0⟩ ⟨2,2,0⟩ ⟨0,0,0,0⟩ ⟨12,0,0,0⟩ rfl rfl (c12_2_0_0 true) (c12_2_2_0 true)

private theorem c13_2_1_2 (s : Bool) :
    flight 13 (basis s) ⟨2,1,2⟩ = (if s then ⟨12,0,0,-8⟩ else ⟨0,4,0,0⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,1,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ ⟨0,0,4,0⟩ ⟨4,0,0,-4⟩ rfl rfl (c12_2_0_2 false) (c12_2_2_2 false)
  | true => exact explicitParents 12 true ⟨2,1,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩ ⟨12,0,0,0⟩ ⟨0,-12,-4,0⟩ rfl rfl (c12_2_0_2 true) (c12_2_2_2 true)

private theorem c13_2_1_4 (s : Bool) :
    flight 13 (basis s) ⟨2,1,4⟩ = (if s then ⟨0,-6,-2,0⟩ else ⟨-6,0,0,2⟩) := by
  cases s with
  | false => exact explicitParents 12 false ⟨2,1,4⟩ ⟨2,0,4⟩ ⟨2,2,4⟩ ⟨-6,0,0,0⟩ ⟨0,0,-2,0⟩ rfl rfl (c12_2_0_4 false) (c12_2_2_4 false)
  | true => exact explicitParents 12 true ⟨2,1,4⟩ ⟨2,0,4⟩ ⟨2,2,4⟩ ⟨0,0,-6,0⟩ ⟨-6,0,0,4⟩ rfl rfl (c12_2_0_4 true) (c12_2_2_4 true)

private theorem c14_m2_m1_1 (s : Bool) :
    flight 14 (basis s) ⟨-2,-1,1⟩ = (if s then ⟨-4,0,0,-4⟩ else ⟨0,12,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨-2,-1,1⟩ ⟨-2,-1,0⟩ ⟨-2,-1,2⟩ ⟨0,12,0,0⟩ ⟨8,0,0,-12⟩ rfl rfl (c13_m2_m1_0 false) (c13_m2_m1_2 false)
  | true => exact explicitParents 13 true ⟨-2,-1,1⟩ ⟨-2,-1,0⟩ ⟨-2,-1,2⟩ ⟨-4,0,0,0⟩ ⟨0,0,4,0⟩ rfl rfl (c13_m2_m1_0 true) (c13_m2_m1_2 true)

private theorem c14_m2_m1_3 (s : Bool) :
    flight 14 (basis s) ⟨-2,-1,3⟩ = (if s then ⟨0,4,4,0⟩ else ⟨20,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨-2,-1,3⟩ ⟨-2,-1,2⟩ ⟨-2,-1,4⟩ ⟨8,0,0,-12⟩ ⟨0,-2,-6,0⟩ rfl rfl (c13_m2_m1_2 false) (c13_m2_m1_4 false)
  | true => exact explicitParents 13 true ⟨-2,-1,3⟩ ⟨-2,-1,2⟩ ⟨-2,-1,4⟩ ⟨0,0,4,0⟩ ⟨-2,0,0,6⟩ rfl rfl (c13_m2_m1_2 true) (c13_m2_m1_4 true)

private theorem c14_m2_1_1 (s : Bool) :
    flight 14 (basis s) ⟨-2,1,1⟩ = (if s then ⟨0,-4,4,0⟩ else ⟨12,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨-2,1,1⟩ ⟨-2,1,0⟩ ⟨-2,1,2⟩ ⟨0,0,0,-12⟩ ⟨0,12,8,0⟩ rfl rfl (c13_m2_1_0 false) (c13_m2_1_2 false)
  | true => exact explicitParents 13 true ⟨-2,1,1⟩ ⟨-2,1,0⟩ ⟨-2,1,2⟩ ⟨0,0,-4,0⟩ ⟨4,0,0,0⟩ rfl rfl (c13_m2_1_0 true) (c13_m2_1_2 true)

private theorem c14_m2_1_3 (s : Bool) :
    flight 14 (basis s) ⟨-2,1,3⟩ = (if s then ⟨4,0,0,-4⟩ else ⟨0,20,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨-2,1,3⟩ ⟨-2,1,2⟩ ⟨-2,1,4⟩ ⟨0,12,8,0⟩ ⟨-6,0,0,2⟩ rfl rfl (c13_m2_1_2 false) (c13_m2_1_4 false)
  | true => exact explicitParents 13 true ⟨-2,1,3⟩ ⟨-2,1,2⟩ ⟨-2,1,4⟩ ⟨4,0,0,0⟩ ⟨0,-6,-2,0⟩ rfl rfl (c13_m2_1_2 true) (c13_m2_1_4 true)

private theorem c14_0_m1_1 (s : Bool) :
    flight 14 (basis s) ⟨0,-1,1⟩ = (if s then ⟨0,4,-4,0⟩ else ⟨4,0,0,-4⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩ ⟨0,0,0,-4⟩ ⟨0,4,8,0⟩ rfl rfl (c13_0_m1_0 false) (c13_0_m1_2 false)
  | true => exact explicitParents 13 true ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩ ⟨0,0,4,0⟩ ⟨4,0,0,-8⟩ rfl rfl (c13_0_m1_0 true) (c13_0_m1_2 true)

private theorem c14_0_m1_3 (s : Bool) :
    flight 14 (basis s) ⟨0,-1,3⟩ = (if s then ⟨12,0,0,0⟩ else ⟨0,12,0,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨0,-1,3⟩ ⟨0,-1,2⟩ ⟨0,-1,4⟩ ⟨0,4,8,0⟩ ⟨-6,0,0,6⟩ rfl rfl (c13_0_m1_2 false) (c13_0_m1_4 false)
  | true => exact explicitParents 13 true ⟨0,-1,3⟩ ⟨0,-1,2⟩ ⟨0,-1,4⟩ ⟨4,0,0,-8⟩ ⟨0,-6,-6,0⟩ rfl rfl (c13_0_m1_2 true) (c13_0_m1_4 true)

private theorem c14_0_1_1 (s : Bool) :
    flight 14 (basis s) ⟨0,1,1⟩ = (if s then ⟨4,0,0,4⟩ else ⟨0,4,4,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩ ⟨0,4,0,0⟩ ⟨8,0,0,-4⟩ rfl rfl (c13_0_1_0 false) (c13_0_1_2 false)
  | true => exact explicitParents 13 true ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩ ⟨4,0,0,0⟩ ⟨0,8,4,0⟩ rfl rfl (c13_0_1_0 true) (c13_0_1_2 true)

private theorem c14_0_1_3 (s : Bool) :
    flight 14 (basis s) ⟨0,1,3⟩ = (if s then ⟨0,12,0,0⟩ else ⟨12,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨0,1,3⟩ ⟨0,1,2⟩ ⟨0,1,4⟩ ⟨8,0,0,-4⟩ ⟨0,-6,-6,0⟩ rfl rfl (c13_0_1_2 false) (c13_0_1_4 false)
  | true => exact explicitParents 13 true ⟨0,1,3⟩ ⟨0,1,2⟩ ⟨0,1,4⟩ ⟨0,8,4,0⟩ ⟨-6,0,0,6⟩ rfl rfl (c13_0_1_2 true) (c13_0_1_4 true)

private theorem c14_2_m1_1 (s : Bool) :
    flight 14 (basis s) ⟨2,-1,1⟩ = (if s then ⟨12,0,0,-4⟩ else ⟨0,-4,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨2,-1,1⟩ ⟨2,-1,0⟩ ⟨2,-1,2⟩ ⟨0,-4,0,0⟩ ⟨0,0,0,-4⟩ rfl rfl (c13_2_m1_0 false) (c13_2_m1_2 false)
  | true => exact explicitParents 13 true ⟨2,-1,1⟩ ⟨2,-1,0⟩ ⟨2,-1,2⟩ ⟨12,0,0,0⟩ ⟨0,8,12,0⟩ rfl rfl (c13_2_m1_0 true) (c13_2_m1_2 true)

private theorem c14_2_m1_3 (s : Bool) :
    flight 14 (basis s) ⟨2,-1,3⟩ = (if s then ⟨0,20,4,0⟩ else ⟨4,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨2,-1,3⟩ ⟨2,-1,2⟩ ⟨2,-1,4⟩ ⟨0,0,0,-4⟩ ⟨0,-2,-6,0⟩ rfl rfl (c13_2_m1_2 false) (c13_2_m1_4 false)
  | true => exact explicitParents 13 true ⟨2,-1,3⟩ ⟨2,-1,2⟩ ⟨2,-1,4⟩ ⟨0,8,12,0⟩ ⟨-2,0,0,6⟩ rfl rfl (c13_2_m1_2 true) (c13_2_m1_4 true)

private theorem c14_2_1_1 (s : Bool) :
    flight 14 (basis s) ⟨2,1,1⟩ = (if s then ⟨0,12,4,0⟩ else ⟨-4,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨2,1,1⟩ ⟨2,1,0⟩ ⟨2,1,2⟩ ⟨0,0,0,4⟩ ⟨0,4,0,0⟩ rfl rfl (c13_2_1_0 false) (c13_2_1_2 false)
  | true => exact explicitParents 13 true ⟨2,1,1⟩ ⟨2,1,0⟩ ⟨2,1,2⟩ ⟨0,0,12,0⟩ ⟨12,0,0,-8⟩ rfl rfl (c13_2_1_0 true) (c13_2_1_2 true)

private theorem c14_2_1_3 (s : Bool) :
    flight 14 (basis s) ⟨2,1,3⟩ = (if s then ⟨20,0,0,-4⟩ else ⟨0,4,-4,0⟩) := by
  cases s with
  | false => exact explicitParents 13 false ⟨2,1,3⟩ ⟨2,1,2⟩ ⟨2,1,4⟩ ⟨0,4,0,0⟩ ⟨-6,0,0,2⟩ rfl rfl (c13_2_1_2 false) (c13_2_1_4 false)
  | true => exact explicitParents 13 true ⟨2,1,3⟩ ⟨2,1,2⟩ ⟨2,1,4⟩ ⟨12,0,0,-8⟩ ⟨0,-6,-2,0⟩ rfl rfl (c13_2_1_2 true) (c13_2_1_4 true)

private theorem c15_m1_m1_1 (s : Bool) :
    flight 15 (basis s) ⟨-1,-1,1⟩ = (if s then ⟨0,0,0,8⟩ else ⟨0,8,0,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩ ⟨0,12,-4,0⟩ ⟨4,0,0,-4⟩ rfl rfl (c14_m2_m1_1 false) (c14_0_m1_1 false)
  | true => exact explicitParents 14 true ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩ ⟨-4,0,0,-4⟩ ⟨0,4,-4,0⟩ rfl rfl (c14_m2_m1_1 true) (c14_0_m1_1 true)

private theorem c15_m1_m1_3 (s : Bool) :
    flight 15 (basis s) ⟨-1,-1,3⟩ = (if s then ⟨0,8,12,0⟩ else ⟨16,0,0,12⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨-1,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,-1,3⟩ ⟨20,0,0,4⟩ ⟨0,12,0,0⟩ rfl rfl (c14_m2_m1_3 false) (c14_0_m1_3 false)
  | true => exact explicitParents 14 true ⟨-1,-1,3⟩ ⟨-2,-1,3⟩ ⟨0,-1,3⟩ ⟨0,4,4,0⟩ ⟨12,0,0,0⟩ rfl rfl (c14_m2_m1_3 true) (c14_0_m1_3 true)

private theorem c15_m1_1_1 (s : Bool) :
    flight 15 (basis s) ⟨-1,1,1⟩ = (if s then ⟨0,0,8,0⟩ else ⟨8,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩ ⟨12,0,0,4⟩ ⟨0,4,4,0⟩ rfl rfl (c14_m2_1_1 false) (c14_0_1_1 false)
  | true => exact explicitParents 14 true ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩ ⟨0,-4,4,0⟩ ⟨4,0,0,4⟩ rfl rfl (c14_m2_1_1 true) (c14_0_1_1 true)

private theorem c15_m1_1_3 (s : Bool) :
    flight 15 (basis s) ⟨-1,1,3⟩ = (if s then ⟨8,0,0,12⟩ else ⟨0,16,12,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨-1,1,3⟩ ⟨-2,1,3⟩ ⟨0,1,3⟩ ⟨0,20,-4,0⟩ ⟨12,0,0,0⟩ rfl rfl (c14_m2_1_3 false) (c14_0_1_3 false)
  | true => exact explicitParents 14 true ⟨-1,1,3⟩ ⟨-2,1,3⟩ ⟨0,1,3⟩ ⟨4,0,0,-4⟩ ⟨0,12,0,0⟩ rfl rfl (c14_m2_1_3 true) (c14_0_1_3 true)

private theorem c15_1_m1_1 (s : Bool) :
    flight 15 (basis s) ⟨1,-1,1⟩ = (if s then ⟨0,0,8,0⟩ else ⟨8,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩ ⟨4,0,0,-4⟩ ⟨0,-4,-4,0⟩ rfl rfl (c14_0_m1_1 false) (c14_2_m1_1 false)
  | true => exact explicitParents 14 true ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩ ⟨0,4,-4,0⟩ ⟨12,0,0,-4⟩ rfl rfl (c14_0_m1_1 true) (c14_2_m1_1 true)

private theorem c15_1_m1_3 (s : Bool) :
    flight 15 (basis s) ⟨1,-1,3⟩ = (if s then ⟨12,0,0,16⟩ else ⟨0,12,8,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨1,-1,3⟩ ⟨0,-1,3⟩ ⟨2,-1,3⟩ ⟨0,12,0,0⟩ ⟨4,0,0,4⟩ rfl rfl (c14_0_m1_3 false) (c14_2_m1_3 false)
  | true => exact explicitParents 14 true ⟨1,-1,3⟩ ⟨0,-1,3⟩ ⟨2,-1,3⟩ ⟨12,0,0,0⟩ ⟨0,20,4,0⟩ rfl rfl (c14_0_m1_3 true) (c14_2_m1_3 true)

private theorem c15_1_1_1 (s : Bool) :
    flight 15 (basis s) ⟨1,1,1⟩ = (if s then ⟨0,0,0,8⟩ else ⟨0,8,0,0⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩ ⟨0,4,4,0⟩ ⟨-4,0,0,4⟩ rfl rfl (c14_0_1_1 false) (c14_2_1_1 false)
  | true => exact explicitParents 14 true ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩ ⟨4,0,0,4⟩ ⟨0,12,4,0⟩ rfl rfl (c14_0_1_1 true) (c14_2_1_1 true)

private theorem c15_1_1_3 (s : Bool) :
    flight 15 (basis s) ⟨1,1,3⟩ = (if s then ⟨0,12,16,0⟩ else ⟨12,0,0,8⟩) := by
  cases s with
  | false => exact explicitParents 14 false ⟨1,1,3⟩ ⟨0,1,3⟩ ⟨2,1,3⟩ ⟨12,0,0,0⟩ ⟨0,4,-4,0⟩ rfl rfl (c14_0_1_3 false) (c14_2_1_3 false)
  | true => exact explicitParents 14 true ⟨1,1,3⟩ ⟨0,1,3⟩ ⟨2,1,3⟩ ⟨0,12,0,0⟩ ⟨20,0,0,-4⟩ rfl rfl (c14_0_1_3 true) (c14_2_1_3 true)

private theorem c16_m1_0_1 (s : Bool) :
    flight 16 (basis s) ⟨-1,0,1⟩ = (if s then ⟨-8,0,0,-8⟩ else ⟨0,8,8,0⟩) := by
  cases s with
  | false => exact explicitParents 15 false ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩ ⟨0,8,0,0⟩ ⟨8,0,0,0⟩ rfl rfl (c15_m1_m1_1 false) (c15_m1_1_1 false)
  | true => exact explicitParents 15 true ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩ ⟨0,0,0,8⟩ ⟨0,0,8,0⟩ rfl rfl (c15_m1_m1_1 true) (c15_m1_1_1 true)

private theorem c16_m1_0_3 (s : Bool) :
    flight 16 (basis s) ⟨-1,0,3⟩ = (if s then ⟨0,20,20,0⟩ else ⟨4,0,0,4⟩) := by
  cases s with
  | false => exact explicitParents 15 false ⟨-1,0,3⟩ ⟨-1,-1,3⟩ ⟨-1,1,3⟩ ⟨16,0,0,12⟩ ⟨0,16,12,0⟩ rfl rfl (c15_m1_m1_3 false) (c15_m1_1_3 false)
  | true => exact explicitParents 15 true ⟨-1,0,3⟩ ⟨-1,-1,3⟩ ⟨-1,1,3⟩ ⟨0,8,12,0⟩ ⟨8,0,0,12⟩ rfl rfl (c15_m1_m1_3 true) (c15_m1_1_3 true)

private theorem c16_1_0_1 (s : Bool) :
    flight 16 (basis s) ⟨1,0,1⟩ = (if s then ⟨0,8,8,0⟩ else ⟨8,0,0,8⟩) := by
  cases s with
  | false => exact explicitParents 15 false ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩ ⟨8,0,0,0⟩ ⟨0,8,0,0⟩ rfl rfl (c15_1_m1_1 false) (c15_1_1_1 false)
  | true => exact explicitParents 15 true ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩ ⟨0,0,8,0⟩ ⟨0,0,0,8⟩ rfl rfl (c15_1_m1_1 true) (c15_1_1_1 true)

private theorem c16_1_0_3 (s : Bool) :
    flight 16 (basis s) ⟨1,0,3⟩ = (if s then ⟨-4,0,0,-4⟩ else ⟨0,20,20,0⟩) := by
  cases s with
  | false => exact explicitParents 15 false ⟨1,0,3⟩ ⟨1,-1,3⟩ ⟨1,1,3⟩ ⟨0,12,8,0⟩ ⟨12,0,0,8⟩ rfl rfl (c15_1_m1_3 false) (c15_1_1_3 false)
  | true => exact explicitParents 15 true ⟨1,0,3⟩ ⟨1,-1,3⟩ ⟨1,1,3⟩ ⟨12,0,0,16⟩ ⟨0,12,16,0⟩ rfl rfl (c15_1_m1_3 true) (c15_1_1_3 true)

private theorem c17_m1_0_2 (s : Bool) :
    flight 17 (basis s) ⟨-1,0,2⟩ = (if s then ⟨0,0,0,0⟩ else ⟨0,16,8,0⟩) := by
  cases s with
  | false => exact explicitParents 16 false ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨0,8,8,0⟩ ⟨4,0,0,4⟩ rfl rfl (c16_m1_0_1 false) (c16_m1_0_3 false)
  | true => exact explicitParents 16 true ⟨-1,0,2⟩ ⟨-1,0,1⟩ ⟨-1,0,3⟩ ⟨-8,0,0,-8⟩ ⟨0,20,20,0⟩ rfl rfl (c16_m1_0_1 true) (c16_m1_0_3 true)

private theorem c17_1_0_2 (s : Bool) :
    flight 17 (basis s) ⟨1,0,2⟩ = (if s then ⟨0,16,-8,0⟩ else ⟨0,0,0,0⟩) := by
  cases s with
  | false => exact explicitParents 16 false ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨8,0,0,8⟩ ⟨0,20,20,0⟩ rfl rfl (c16_1_0_1 false) (c16_1_0_3 false)
  | true => exact explicitParents 16 true ⟨1,0,2⟩ ⟨1,0,1⟩ ⟨1,0,3⟩ ⟨0,8,8,0⟩ ⟨-4,0,0,-4⟩ rfl rfl (c16_1_0_1 true) (c16_1_0_3 true)

private theorem c18_0_0_2 (s : Bool) :
    flight 18 (basis s) ⟨0,0,2⟩ = (if s then ⟨0,0,0,24⟩ else ⟨0,24,0,0⟩) := by
  cases s with
  | false => exact explicitParents 17 false ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨0,16,8,0⟩ ⟨0,0,0,0⟩ rfl rfl (c17_m1_0_2 false) (c17_1_0_2 false)
  | true => exact explicitParents 17 true ⟨0,0,2⟩ ⟨-1,0,2⟩ ⟨1,0,2⟩ ⟨0,0,0,0⟩ ⟨0,16,-8,0⟩ rfl rfl (c17_m1_0_2 true) (c17_1_0_2 true)

-- END generated predecessor certificate
theorem remote18 :
    flight 18 (basis true) remote = ⟨0,0,0,24⟩ ∧
    flight 18 (basis false) remote = ⟨0,24,0,0⟩ := by
  exact ⟨c18_0_0_2 true,c18_0_0_2 false⟩

private theorem six (u : V3 → Num4) : many 6 u = flight 18 u := rfl

private theorem sixFirst (F : JField) :
    out (Field134.oneLap true (Field134.oneLap true F)) =
      Field134.laps false 4 (Field134.laps true 6 F) := rfl

private theorem advance (s : Room) :
    (FieldLap130.afterLap true s).1.2 = Field134.oneLap true s.1.2 := rfl

/-- Two actual first-way preparation laps, then the unchanged 24 flight ticks.
The component order is the native joint order at the fixed remote writer. -/
theorem brightJoint (n : Fin 4) (sender : Bool) :
    (NativeFlight134.endRoom (FieldLap130.afterLap true
      (FieldLap130.afterLap true (delivered n sender)))).1.2 remote remote =
        (⟨0,0,-768,0⟩,⟨768,0,0,0⟩) := by
  rw [PhaseTest134.reachedField]
  rw [advance,advance,Relay157.sourceField,sixFirst,Field134.decompose]
  simp only [Field134.lapsAdd, Field134.firstProduct,Field134.secondProduct,
    six, Field134.four, Field134.flightScale]
  simp only [Field134.plus,TwoWaysGrid.pairF,Field134.scale,
    remote18.1,remote18.2,Relay157.remoteColumns.1,Relay157.remoteColumns.2]
  rfl

theorem brightWriter (n : Fin 4) (sender : Bool) :
    runs (writer remote) (NativeFlight134.endRoom (FieldLap130.afterLap true
      (FieldLap130.afterLap true (delivered n sender)))) := by
  change gainPair false
    ((NativeFlight134.endRoom (FieldLap130.afterLap true
      (FieldLap130.afterLap true (delivered n sender)))).1.2 remote remote) ≠ _
  rw [brightJoint]
  decide

end Seeker.Numeric158
