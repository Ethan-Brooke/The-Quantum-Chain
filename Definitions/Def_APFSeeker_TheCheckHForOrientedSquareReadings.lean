/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheCheckHForOrientedSquareReadings
title: Check h in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, CheckH143.lean and its original source and build records.
statement: Defines check h data for oriented square readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_tube_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.CheckH143

open APFOne.TubesInSpace APFOne.TheHandOfAPlace

open Seeker.Incidence139

abbrev P := ℤ × ℤ × ℤ

abbrev Near (a b : P) := a.1 % 4 = b.1 % 4 ∧ a.2.1 % 4 = b.2.1 % 4

def residue (x : ℤ) : Fin 4 := ⟨(x%4).toNat, by omega⟩

def rep (x y : Fin 4) : P := (x.val,y.val,0)

def reduced (p : P) := rep (residue p.1) (residue p.2.1)

def turn (d : Fin 8) : Fin 24 := ⟨if d.val < 4 then d.val else d.val+4, by split <;> omega⟩

def which (j : Fin 16) : Fin 8 := ⟨j.val/2, by omega⟩

def move (j : Fin 16) : P := ![(0,0,0),(2,2,0),(1,1,0),(3,3,0),
  (1,2,0),(3,0,0),(0,3,0),(2,1,0),(1,3,0),(3,1,0),(0,1,0),(2,3,0),
  (1,0,0),(3,2,0),(0,2,0),(2,0,0)] j

end Seeker.CheckH143
