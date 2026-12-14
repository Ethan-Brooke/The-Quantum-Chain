/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheGlobalForOrientedSquareReadings
title: Global in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Global143.lean and its original source and build records.
statement: Uniformly reverse the signs of all tubes, or leave them at +1.
-/
import Theorems.Thm_APFSeeker_the_square_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_planar_trial_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section

set_option autoImplicit false

namespace Seeker.Global143

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139

/-- Uniformly reverse the signs of all tubes, or leave them at +1. -/
def pattern (neg : Bool) (x y : ℤ) : ZMod 4 :=
  if neg then -(Geometry142.pattern false x y) else Geometry142.pattern false x y

def links (neg : Bool) : LinksQ := Patterns139.links (pattern neg)

end Seeker.Global143
