/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_strip_control_statements_for_perpendicular_strip_reading
title: Strip control in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, StripControl148.lean and its original source and build records.
statement: The signed count at this perpendicular edge together with all horizontal counts still gives the same data on two covered fields with different flank laws.
-/
import Definitions.Def_APFSeeker_TheStripControlForPerpendicularStripReading

set_option autoImplicit false

namespace Seeker.StripControl148

open Seeker.StripRead147 Seeker.Rect616 Seeker.Patterns139

open APFOne.TilingUnderH APFOne.TubesInSpace Seeker.Incidence139

/-- The perpendicular rectangle at (2,0) reads the offset parity in column 2. -/
theorem parity (d : ℤ → ℤ) :
    vertical (links (pattern d)) 2 0 0 = if d 2 % 2 = 0 then 1 else 0 := by
  rw [verticalSum]
  simp only [xy,prescribed,eq_self,if_true]
  change pattern d 2 0 + pattern d 1 0 = _
  have erase : pattern d 1 0 = 0 := by norm_num [pattern]
  rw [erase,add_zero]
  by_cases even : d 2 % 2 = 0
  · have h : (0-d 2)%2=0 := by omega
    have both : (2 : ℤ)%2 = 0 ∧ (0-d 2)%2=0 := ⟨by decide,h⟩
    simp only [pattern,if_pos even,if_pos both]
  · have h : ¬ ((2 : ℤ)%2 = 0 ∧ (0-d 2)%2=0) := by omega
    simp only [pattern,if_neg even,if_neg h]

theorem positiveMisaligned :
    let L := links (pattern remoteShift)
    K3 (squareFlux L) ∧ closure (squareFlux L) ∧ vertical L 2 0 0 = 1 ∧
      ¬ Flank142.alike (planeTurns L 0) := by
  intro L
  refine ⟨Models142.spatialK _ (covered remoteShift 0), closed _,?_,?_⟩
  · rw [parity]; decide
  · intro f
    have mid : ((3,0) : ℤ × ℤ) ∉ planeTurns L 0 := by
      rw [membership]; decide
    have left := (membership remoteShift 2 0 0).mpr (by decide)
    have right : ((4,0) : ℤ × ℤ) ∉ planeTurns L 0 := by
      rw [membership]; decide
    exact right ((f 3 0 mid).2.mp left)

/-- The signed count at this perpendicular edge together with all horizontal counts
still gives the same data on two covered fields with different flank laws. -/
theorem noDecision :
    ¬ ∃ D : (ℤ → ℤ → ℤ → ZMod 4) → ZMod 4 → Prop, ∀ d : ℤ → ℤ,
      D (horizontal (links (pattern d))) (vertical (links (pattern d)) 2 0 0) ↔
        Flank142.alike (planeTurns (links (pattern d)) 0) := by
  rintro ⟨D, law⟩
  let straight : ℤ → ℤ := fun _ => 0
  have shape : planeTurns (links (pattern straight)) 0 = tubeArray (0,0) := by
    ext ⟨x,y⟩
    rw [membership]
    simp [tubeArray,straight]
  have aligned := (Flank142.tube _ (covered straight 0)).mp ⟨(0,0),shape⟩
  obtain ⟨_,_,remoteRead,unequal⟩ := positiveMisaligned
  have table : horizontal (links (pattern straight)) = horizontal (links (pattern remoteShift)) := by
    funext x y z
    rw [everyHorizontal,everyHorizontal]
  have yes := (law straight).mpr aligned
  have straightRead : vertical (links (pattern straight)) 2 0 0 = 1 := by rw [parity]; decide
  rw [table,straightRead,← remoteRead] at yes
  exact unequal ((law remoteShift).mp yes)

end Seeker.StripControl148
