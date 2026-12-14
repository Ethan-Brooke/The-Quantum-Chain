/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_ThePeriodForStripHomogeneity
title: Period in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Period159.lean and its original source and build records.
statement: All elementary squares of the 4 by 2 by 2 spatial period, indexed by normal and lower corner, with coordinates added modulo each axis length.
-/
import Theorems.Thm_APFSeeker_the_result_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFOccupant_where_every_place_sees_a_turned_square_A2s_least_price_at_epsilon_each_is_met_just_where_every_place_has_one_so_K_comes_from_least_price_without_every_place_alike

set_option autoImplicit false

namespace Seeker.Period159

open APFOccupant.LeastPrice APFOne.TilingUnderH

open Seeker.StripRead147 Seeker.Rect616 Seeker.Patterns139

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Receiver148

/-- Shift the columns at 0 mod 4; column 2 stays in place. -/
def offset (x : ℤ) : ℤ := if x % 4 = 0 then 1 else 0

abbrev initial (z : ℤ) := planeTurns (links (pattern offset)) z

abbrev Cell := Fin 4 × Fin 2

def sites (q : Cell) : Finset Cell :=
  {(q.1,q.2),(q.1+1,q.2),(q.1,q.2+1),(q.1+1,q.2+1)}

def turned : Finset Cell := {(0,1),(2,0)}

abbrev Site3 := Fin 4 × Fin 2 × Fin 2

abbrev Face3 := Fin 3 × Site3

/-- All elementary squares of the 4 by 2 by 2 spatial period, indexed by
    normal and lower corner, with coordinates added modulo each axis length. -/
def sites3 : Face3 → Finset Site3
  | (n,x,y,z) =>
    if n = 0 then {(x,y,z),(x,y+1,z),(x,y,z+1),(x,y+1,z+1)}
    else if n = 1 then {(x,y,z),(x+1,y,z),(x,y,z+1),(x+1,y,z+1)}
    else {(x,y,z),(x+1,y,z),(x,y+1,z),(x+1,y+1,z)}

def turned3 : Finset Face3 := {(2,0,1,0),(2,2,0,0),(2,0,1,1),(2,2,0,1)}

end Seeker.Period159
