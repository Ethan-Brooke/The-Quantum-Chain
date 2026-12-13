/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_TheFlatNativeImpulseColumnsAndTheThreeFlightSites
title: The two home impulses and three sites of the original flat flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 6 MarkGrid.tickField and MarkGrid.onlyAt on the original integer grid.
statement: Defines the flat one-coordinate flight and its two literal home impulses at the original origin.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3
namespace Seeker.Field134

def firstSite : V3 := ⟨-2,2,0⟩

def secondSite : V3 := ⟨4,2,2⟩

def thirdSite : V3 := ⟨0,-2,2⟩

def flight : Nat → (V3 → Num4) → V3 → Num4
  | 0, f => f
  | n+1, f => MarkGrid.tickField (⟨(n+1)%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) (flight n f)

def basis (side : Bool) : V3 → Num4 :=
  MarkGrid.onlyAt (⟨0,0,0⟩ : V3) (if side then ⟨1,0,0,0⟩ else ⟨0,0,1,0⟩)

end Seeker.Field134
