/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheEnergyForFieldReadingsOnTheTwoLinkSources
title: Energy in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Energy144.lean and its original source and build records.
statement: A single score of the combined signed flux, on the two sampled squares. This is an arithmetic diagnostic in the unit character.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Energy144

open APFOne APFOne.Quarter APFOne.TubesInSpace APFOne.TheHandOfAPlace

open Seeker.Incidence139

def hop (r : Bool) (x y : ℤ) : ZMod 4 :=
  if r then -cbLinks 1 ⟨x,y,0⟩ else cbLinks 1 ⟨x,y,0⟩

def residue (x : ℤ) : Fin 4 := ⟨(x%4).toNat,by omega⟩

/-- Elementary Wilson penalty in the chosen unit character of the cyclic four. -/
noncomputable def wilson (a : ZMod 4) : ℝ := 1 - (Complex.I ^ a.val).re

/-- A single score of the combined signed flux, on the two sampled squares.
This is an arithmetic diagnostic in the unit character. -/
noncomputable def jointScore (checker rev : Bool) : ℝ :=
  let F := squareFlux (Sides143.table checker rev)
  wilson (F 2 (0,2,0) + F 2 (0,4,0))

end Seeker.Energy144
