/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_TheSymmetryForStripHomogeneity
title: Symmetry in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Symmetry159.lean and its original source and build records.
statement: This is the initial plane of the particular served link table in Result148.positiveAndOptional, before any B06 write.
-/
import Theorems.Thm_APFSeeker_the_strip_control_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFOccupant_held_all_the_way_round_the_occupants_reading_settles_just_where_the_round_keeps_the_world_so_the_tube_array_held_both_ways_it_settles_on_the_sheared_tiling

set_option autoImplicit false

namespace Seeker.Symmetry159

open APFOne.TilingUnderH APFOccupant.OneRound APFOccupant.AllRound

open Seeker.StripRead147 Seeker.StripControl148 Seeker.Rect616 Seeker.Patterns139

/-- This is the initial plane of the particular served link table in
    Result148.positiveAndOptional, before any B06 write. -/
abbrev initialPlane : Set (ℤ × ℤ) := planeTurns (links (pattern remoteShift)) 0

end Seeker.Symmetry159
