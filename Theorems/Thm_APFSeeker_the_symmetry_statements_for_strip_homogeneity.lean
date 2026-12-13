/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_symmetry_statements_for_strip_homogeneity
title: Symmetry in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Symmetry159.lean and its original source and build records.
statement: Geometric half-turn control on the very same plane. The centre is a turned square in the shifted strip and both-way readings settle there.
-/
import Definitions.Def_APFSeeker_TheSymmetryForStripHomogeneity

set_option autoImplicit false

namespace Seeker.Symmetry159

open APFOne.TilingUnderH APFOccupant.OneRound APFOccupant.AllRound

open Seeker.StripRead147 Seeker.StripControl148 Seeker.Rect616 Seeker.Patterns139

theorem noTube : ¬ ∃ c, initialPlane = tubeArray c := by
  intro tube
  exact positiveMisaligned.2.2.2 ((Flank142.tube initialPlane (covered remoteShift 0)).1 tube)

/-- This is the geometric action on square labels from pass 610.
    R186 leaves its identification with an occupant's round open. -/
theorem noQuarterTurn (k : Fin 4) (hk : k = 1 ∨ k = 3) (t : ℤ × ℤ) :
    ¬ keeps initialPlane k t := by
  intro h
  exact noTube (any_quarter_turn_of_the_grid_keeping_a_world_with_one_at_every_place_makes_it_a_tube_array
    initialPlane (covered remoteShift 0) k hk t h)

/-- Use the settled-readings predicate of pass 611, with the centre quantified
    only once and the square being read ranging over the plane. -/
theorem noSettledAllRound (centre : ℤ × ℤ) : ¬ SettledAllRound initialPlane centre := by
  intro h
  exact noTube (held_all_round_with_every_reading_settled_and_one_at_every_place_the_world_is_a_tube_array
    initialPlane (covered remoteShift 0) centre h)

/-- Geometric half-turn control on the very same plane. The centre is a turned
    square in the shifted strip and both-way readings settle there. -/
theorem settledBothWays :
    (4,1) ∈ initialPlane ∧ SettledBothWays initialPlane (4,1) := by
  constructor
  · exact (membership remoteShift 4 1 0).2 (by decide)
  · apply (held_both_ways_every_reading_settles_just_where_twice_round_keeps_the_world
      initialPlane (4,1)).2
    rintro ⟨x,y⟩ hs
    change (x,y) ∈ planeTurns (links (pattern remoteShift)) 0 at hs
    rw [membership] at hs
    change (4 + 1 - (1 - 4 + x), 1 - 4 + (4 + 1 - y)) ∈
      planeTurns (links (pattern remoteShift)) 0
    rw [membership]
    unfold remoteShift at hs ⊢
    split at hs <;> split <;> omega

end Seeker.Symmetry159
