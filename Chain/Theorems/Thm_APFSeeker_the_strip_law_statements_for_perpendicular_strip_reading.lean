/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_strip_law_statements_for_perpendicular_strip_reading
title: Strip law in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, StripLaw148.lean and its original source and build records.
statement: On offset strips, equal flanks at every blank square are equivalent to adjacent even strip starts having the same offset parity.
-/
import Theorems.Thm_APFSeeker_the_strip_control_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.StripLaw148

open Seeker.StripRead147 Seeker.Rect616 Seeker.Patterns139

/-- On offset strips, equal flanks at every blank square are equivalent to
adjacent even strip starts having the same offset parity. -/
theorem flankIffAdjacent (d : ℤ → ℤ) (z : ℤ) :
    Flank142.alike (planeTurns (links (pattern d)) z) ↔
      ∀ x : ℤ, x % 2 = 0 → d x % 2 = d (x + 2) % 2 := by
  constructor
  · intro law x even
    have blank : (x + 1,d x) ∉ planeTurns (links (pattern d)) z := by
      rw [membership]
      omega
    have left := (membership d x (d x) z).mpr ⟨even,by simp⟩
    have across := (law (x + 1) (d x) blank).2
    have prev : x + 1 - 1 = x := by omega
    have next : x + 1 + 1 = x + 2 := by omega
    rw [prev,next] at across
    have offsets := ((membership d (x + 2) (d x) z).mp (across.mp left)).2
    omega
  · intro same x y _
    constructor
    · simp only [membership]
      omega
    · simp only [membership]
      by_cases even : (x - 1) % 2 = 0
      · have parity := same (x - 1) even
        have next : x - 1 + 2 = x + 1 := by omega
        rw [next] at parity
        omega
      · omega

end Seeker.StripLaw148
