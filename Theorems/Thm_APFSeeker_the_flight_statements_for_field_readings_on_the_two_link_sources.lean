/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_flight_statements_for_field_readings_on_the_two_link_sources
title: Flight in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Flight144.lean and its original source and build records.
statement: Separate four-key experiment on the two supplied geometries. This is the existing native direct make/reread, with the whole task and future bill.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Flight144

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open Seeker.Native142 (value atNamed outside)

open Seeker.Sides143 (table)

private theorem s0_0_0_0 (checker rev : Bool) :
    value (table checker rev) 0 ⟨0,0,0⟩ = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by
  rfl

private theorem s1_0_m1_0 (checker rev : Bool) :
    value (table checker rev) 1 ⟨0,-1,0⟩ = (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 0 ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩
    zeroJ (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 0 ⟨0,-2,0⟩ (by decide +kernel)) (s0_0_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s1_0_1_0 (checker rev : Bool) :
    value (table checker rev) 1 ⟨0,1,0⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 0 ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩
    (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s0_0_0_0 checker rev) (outside (table checker rev) 0 ⟨0,2,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s2_0_m1_m1 (checker rev : Bool) :
    value (table checker rev) 2 ⟨0,-1,-1⟩ = (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) := by
  exact atNamed (table checker rev) 1 ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩
    zeroJ (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 1 ⟨0,-1,-2⟩ (by decide +kernel)) (s1_0_m1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s2_0_m1_1 (checker rev : Bool) :
    value (table checker rev) 2 ⟨0,-1,1⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 1 ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩
    (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s1_0_m1_0 checker rev) (outside (table checker rev) 1 ⟨0,-1,2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s2_0_1_m1 (checker rev : Bool) :
    value (table checker rev) 2 ⟨0,1,-1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 1 ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 1 ⟨0,1,-2⟩ (by decide +kernel)) (s1_0_1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s2_0_1_1 (checker rev : Bool) :
    value (table checker rev) 2 ⟨0,1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 1 ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s1_0_1_0 checker rev) (outside (table checker rev) 1 ⟨0,1,2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_m1_m1_m1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨-1,-1,-1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) := by
  exact atNamed (table checker rev) 2 ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 2 ⟨-2,-1,-1⟩ (by decide +kernel)) (s2_0_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_m1_m1_1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨-1,-1,1⟩ = (⟨0,0,0,0⟩,⟨0,4,4,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩
    zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 2 ⟨-2,-1,1⟩ (by decide +kernel)) (s2_0_m1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_m1_1_m1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨-1,1,-1⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 2 ⟨-2,1,-1⟩ (by decide +kernel)) (s2_0_1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_m1_1_1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨-1,1,1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 2 ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 2 ⟨-2,1,1⟩ (by decide +kernel)) (s2_0_1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_1_m1_m1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨1,-1,-1⟩ = (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩
    (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) zeroJ (⟨4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s2_0_m1_m1 checker rev) (outside (table checker rev) 2 ⟨2,-1,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_1_m1_1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨1,-1,1⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩
    (⟨0,4,4,0⟩,⟨0,0,0,0⟩) zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s2_0_m1_1 checker rev) (outside (table checker rev) 2 ⟨2,-1,1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_1_1_m1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨1,1,-1⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s2_0_1_m1 checker rev) (outside (table checker rev) 2 ⟨2,1,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s3_1_1_1 (checker rev : Bool) :
    value (table checker rev) 3 ⟨1,1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 2 ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s2_0_1_1 checker rev) (outside (table checker rev) 2 ⟨2,1,1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_m1_m2_m1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨-1,-2,-1⟩ = (⟨0,0,0,0⟩,⟨0,4,4,0⟩) := by
  exact atNamed (table checker rev) 3 ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 3 ⟨-1,-3,-1⟩ (by decide +kernel)) (s3_m1_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_m1_m2_1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨-1,-2,1⟩ = (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 3 ⟨-1,-2,1⟩ ⟨-1,-3,1⟩ ⟨-1,-1,1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 3 ⟨-1,-3,1⟩ (by decide +kernel)) (s3_m1_m1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_m1_0_m1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨-1,0,-1⟩ = (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) := by
  exact atNamed (table checker rev) 3 ⟨-1,0,-1⟩ ⟨-1,-1,-1⟩ ⟨-1,1,-1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (s3_m1_m1_m1 checker rev) (s3_m1_1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_m1_0_1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨-1,0,1⟩ = (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (table checker rev) 3 ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩
    (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (s3_m1_m1_1 checker rev) (s3_m1_1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_1_m2_m1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨1,-2,-1⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) := by
  exact atNamed (table checker rev) 3 ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩
    zeroJ (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 3 ⟨1,-3,-1⟩ (by decide +kernel)) (s3_1_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_1_m2_1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨1,-2,1⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))) := by
  exact atNamed (table checker rev) 3 ⟨1,-2,1⟩ ⟨1,-3,1⟩ ⟨1,-1,1⟩
    zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 3 ⟨1,-3,1⟩ (by decide +kernel)) (s3_1_m1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_1_0_m1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨1,0,-1⟩ = (if rev then (⟨4,0,0,-4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩)) := by
  exact atNamed (table checker rev) 3 ⟨1,0,-1⟩ ⟨1,-1,-1⟩ ⟨1,1,-1⟩
    (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (if rev then (⟨4,0,0,-4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (s3_1_m1_m1 checker rev) (s3_1_1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s4_1_0_1 (checker rev : Bool) :
    value (table checker rev) 4 ⟨1,0,1⟩ = (if rev then (⟨0,4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,-4,0⟩)) := by
  exact atNamed (table checker rev) 3 ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩
    (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (if rev then (⟨0,4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (s3_1_m1_1 checker rev) (s3_1_1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_m1_m2_m2 (checker rev : Bool) :
    value (table checker rev) 5 ⟨-1,-2,-2⟩ = (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 4 ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 4 ⟨-1,-2,-3⟩ (by decide +kernel)) (s4_m1_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_m1_m2_0 (checker rev : Bool) :
    value (table checker rev) 5 ⟨-1,-2,0⟩ = (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩) := by
  exact atNamed (table checker rev) 4 ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩
    (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (s4_m1_m2_m1 checker rev) (s4_m1_m2_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_m1_0_m2 (checker rev : Bool) :
    value (table checker rev) 5 ⟨-1,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) := by
  exact atNamed (table checker rev) 4 ⟨-1,0,-2⟩ ⟨-1,0,-3⟩ ⟨-1,0,-1⟩
    zeroJ (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,-8,0,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 4 ⟨-1,0,-3⟩ (by decide +kernel)) (s4_m1_0_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_m1_0_0 (checker rev : Bool) :
    value (table checker rev) 5 ⟨-1,0,0⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) := by
  exact atNamed (table checker rev) 4 ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩
    (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,8⟩)
    (by decide +kernel) (by decide +kernel) (s4_m1_0_m1 checker rev) (s4_m1_0_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_1_m2_m2 (checker rev : Bool) :
    value (table checker rev) 5 ⟨1,-2,-2⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) := by
  exact atNamed (table checker rev) 4 ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 4 ⟨1,-2,-3⟩ (by decide +kernel)) (s4_1_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_1_m2_0 (checker rev : Bool) :
    value (table checker rev) 5 ⟨1,-2,0⟩ = (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩) else (⟨-4,0,0,4⟩,⟨0,4,4,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,4,4,0⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩))) := by
  exact atNamed (table checker rev) 4 ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))) (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩) else (⟨-4,0,0,4⟩,⟨0,4,4,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,4,4,0⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (s4_1_m2_m1 checker rev) (s4_1_m2_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_1_0_m2 (checker rev : Bool) :
    value (table checker rev) 5 ⟨1,0,-2⟩ = (if rev then (⟨0,0,0,0⟩,⟨4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩)) := by
  exact atNamed (table checker rev) 4 ⟨1,0,-2⟩ ⟨1,0,-3⟩ ⟨1,0,-1⟩
    zeroJ (if rev then (⟨4,0,0,-4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩)) (if rev then (⟨0,0,0,0⟩,⟨4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 4 ⟨1,0,-3⟩ (by decide +kernel)) (s4_1_0_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s5_1_0_0 (checker rev : Bool) :
    value (table checker rev) 5 ⟨1,0,0⟩ = (if rev then (⟨4,4,-4,-4⟩,⟨-4,4,4,-4⟩) else (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩)) := by
  exact atNamed (table checker rev) 4 ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩
    (if rev then (⟨4,0,0,-4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩)) (if rev then (⟨0,4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,-4,0⟩)) (if rev then (⟨4,4,-4,-4⟩,⟨-4,4,4,-4⟩) else (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩))
    (by decide +kernel) (by decide +kernel) (s4_1_0_m1 checker rev) (s4_1_0_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_m2_m2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,-2,-2⟩ = (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) := by
  exact atNamed (table checker rev) 5 ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩
    zeroJ (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 5 ⟨-3,-2,-2⟩ (by decide +kernel)) (s5_m1_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_m2_m2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,-2,0⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) := by
  exact atNamed (table checker rev) 5 ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩
    zeroJ (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 5 ⟨-3,-2,0⟩ (by decide +kernel)) (s5_m1_m2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_m2_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,0,-2⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) := by
  exact atNamed (table checker rev) 5 ⟨-2,0,-2⟩ ⟨-3,0,-2⟩ ⟨-1,0,-2⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 5 ⟨-3,0,-2⟩ (by decide +kernel)) (s5_m1_0_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_m2_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,0,0⟩ = zeroJ := by
  exact atNamed (table checker rev) 5 ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩
    zeroJ (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) zeroJ
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 5 ⟨-3,0,0⟩ (by decide +kernel)) (s5_m1_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_0_m2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,-2,-2⟩ = (if checker then (if rev then (⟨0,4,4,0⟩,⟨0,4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩))) := by
  exact atNamed (table checker rev) 5 ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩
    (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) (if checker then (if rev then (⟨0,4,4,0⟩,⟨0,4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩)))
    (by decide +kernel) (by decide +kernel) (s5_m1_m2_m2 checker rev) (s5_1_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_0_m2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,-2,0⟩ = zeroJ := by
  exact atNamed (table checker rev) 5 ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩
    (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩) (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩) else (⟨-4,0,0,4⟩,⟨0,4,4,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,4,4,0⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩))) zeroJ
    (by decide +kernel) (by decide +kernel) (s5_m1_m2_0 checker rev) (s5_1_m2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_0_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,0,-2⟩ = (if rev then (⟨8,0,0,0⟩,⟨-4,-4,-4,-4⟩) else (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩)) := by
  exact atNamed (table checker rev) 5 ⟨0,0,-2⟩ ⟨-1,0,-2⟩ ⟨1,0,-2⟩
    (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) (if rev then (⟨0,0,0,0⟩,⟨4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩)) (if rev then (⟨8,0,0,0⟩,⟨-4,-4,-4,-4⟩) else (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩))
    (by decide +kernel) (by decide +kernel) (s5_m1_0_m2 checker rev) (s5_1_0_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_0_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,0,0⟩ = (if rev then (⟨0,0,-16,0⟩,⟨8,8,-8,-8⟩) else (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩)) := by
  exact atNamed (table checker rev) 5 ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩
    (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) (if rev then (⟨4,4,-4,-4⟩,⟨-4,4,4,-4⟩) else (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩)) (if rev then (⟨0,0,-16,0⟩,⟨8,8,-8,-8⟩) else (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩))
    (by decide +kernel) (by decide +kernel) (s5_m1_0_0 checker rev) (s5_1_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_2_m2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,-2,-2⟩ = (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 5 ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s5_1_m2_m2 checker rev) (outside (table checker rev) 5 ⟨3,-2,-2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_2_m2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,-2,0⟩ = (if checker then (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 5 ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩
    (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩) else (⟨-4,0,0,4⟩,⟨0,4,4,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,4,4,0⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩))) zeroJ (if checker then (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s5_1_m2_0 checker rev) (outside (table checker rev) 5 ⟨3,-2,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_2_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,0,-2⟩ = (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 5 ⟨2,0,-2⟩ ⟨1,0,-2⟩ ⟨3,0,-2⟩
    (if rev then (⟨0,0,0,0⟩,⟨4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩)) zeroJ (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (s5_1_0_m2 checker rev) (outside (table checker rev) 5 ⟨3,0,-2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s6_2_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,0,0⟩ = zeroJ := by
  exact atNamed (table checker rev) 5 ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩
    (if rev then (⟨4,4,-4,-4⟩,⟨-4,4,4,-4⟩) else (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩)) zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (s5_1_0_0 checker rev) (outside (table checker rev) 5 ⟨3,0,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_m2_m3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,-3,-2⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) := by
  exact atNamed (table checker rev) 6 ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨-2,-4,-2⟩ (by decide +kernel)) (s6_m2_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_m2_m3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,-3,0⟩ = (⟨0,0,0,0⟩,⟨0,8,8,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨-2,-3,0⟩ ⟨-2,-4,0⟩ ⟨-2,-2,0⟩
    zeroJ (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) (⟨0,0,0,0⟩,⟨0,8,8,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨-2,-4,0⟩ (by decide +kernel)) (s6_m2_m2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_m2_m1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,-1,-2⟩ = (if rev then (⟨0,4,4,0⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨-2,-1,-2⟩ ⟨-2,-2,-2⟩ ⟨-2,0,-2⟩
    (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) (if rev then (⟨0,4,4,0⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩))
    (by decide +kernel) (by decide +kernel) (s6_m2_m2_m2 checker rev) (s6_m2_0_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_m2_m1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,-1,0⟩ = (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) zeroJ (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (s6_m2_m2_0 checker rev) (s6_m2_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_0_m3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,-3,-2⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨-4,4,4,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩))) := by
  exact atNamed (table checker rev) 6 ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩
    zeroJ (if checker then (if rev then (⟨0,4,4,0⟩,⟨0,4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨-4,4,4,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨0,-4,-2⟩ (by decide +kernel)) (s6_0_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_0_m3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,-3,0⟩ = zeroJ := by
  exact atNamed (table checker rev) 6 ⟨0,-3,0⟩ ⟨0,-4,0⟩ ⟨0,-2,0⟩
    zeroJ zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨0,-4,0⟩ (by decide +kernel)) (s6_0_m2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_0_m1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,-1,-2⟩ = (if checker then (if rev then (⟨-4,4,4,4⟩,⟨4,4,-4,4⟩) else (⟨4,4,4,-4⟩,⟨4,-4,4,4⟩)) else (if rev then (⟨4,4,4,-4⟩,⟨4,4,-4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩))) := by
  exact atNamed (table checker rev) 6 ⟨0,-1,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,-2⟩
    (if checker then (if rev then (⟨0,4,4,0⟩,⟨0,4,4,0⟩) else (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,-4,-4,0⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩))) (if rev then (⟨8,0,0,0⟩,⟨-4,-4,-4,-4⟩) else (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩)) (if checker then (if rev then (⟨-4,4,4,4⟩,⟨4,4,-4,4⟩) else (⟨4,4,4,-4⟩,⟨4,-4,4,4⟩)) else (if rev then (⟨4,4,4,-4⟩,⟨4,4,-4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩)))
    (by decide +kernel) (by decide +kernel) (s6_0_m2_m2 checker rev) (s6_0_0_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_0_m1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,-1,0⟩ = (if rev then (⟨0,0,0,0⟩,⟨8,-8,-24,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩)) := by
  exact atNamed (table checker rev) 6 ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩
    zeroJ (if rev then (⟨0,0,-16,0⟩,⟨8,8,-8,-8⟩) else (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩)) (if rev then (⟨0,0,0,0⟩,⟨8,-8,-24,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩))
    (by decide +kernel) (by decide +kernel) (s6_0_m2_0 checker rev) (s6_0_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_2_m3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,-3,-2⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) := by
  exact atNamed (table checker rev) 6 ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩
    zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨2,-4,-2⟩ (by decide +kernel)) (s6_2_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_2_m3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,-3,0⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))) := by
  exact atNamed (table checker rev) 6 ⟨2,-3,0⟩ ⟨2,-4,0⟩ ⟨2,-2,0⟩
    zeroJ (if checker then (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 6 ⟨2,-4,0⟩ (by decide +kernel)) (s6_2_m2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_2_m1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,-1,-2⟩ = (if rev then (⟨4,0,0,-4⟩,⟨4,4,4,4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) := by
  exact atNamed (table checker rev) 6 ⟨2,-1,-2⟩ ⟨2,-2,-2⟩ ⟨2,0,-2⟩
    (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) (if rev then (⟨4,0,0,-4⟩,⟨4,4,4,4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩))
    (by decide +kernel) (by decide +kernel) (s6_2_m2_m2 checker rev) (s6_2_0_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s7_2_m1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,-1,0⟩ = (⟨0,8,8,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩
    (if checker then (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩))) zeroJ (⟨0,8,8,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (s6_2_m2_0 checker rev) (s6_2_0_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_m2_m3_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,-3,-3⟩ = (⟨0,0,0,0⟩,⟨0,4,4,0⟩) := by
  exact atNamed (table checker rev) 7 ⟨-2,-3,-3⟩ ⟨-2,-3,-4⟩ ⟨-2,-3,-2⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨-2,-3,-4⟩ (by decide +kernel)) (s7_m2_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_m2_m3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,-3,-1⟩ = (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩) := by
  exact atNamed (table checker rev) 7 ⟨-2,-3,-1⟩ ⟨-2,-3,-2⟩ ⟨-2,-3,0⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,8,8,0⟩) (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩)
    (by decide +kernel) (by decide +kernel) (s7_m2_m3_m2 checker rev) (s7_m2_m3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_m2_m1_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,-1,-3⟩ = (if rev then (⟨0,0,0,0⟩,⟨8,4,4,0⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) := by
  exact atNamed (table checker rev) 7 ⟨-2,-1,-3⟩ ⟨-2,-1,-4⟩ ⟨-2,-1,-2⟩
    zeroJ (if rev then (⟨0,4,4,0⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) (if rev then (⟨0,0,0,0⟩,⟨8,4,4,0⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨-2,-1,-4⟩ (by decide +kernel)) (s7_m2_m1_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_m2_m1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,-1,-1⟩ = (if rev then (⟨-8,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (table checker rev) 7 ⟨-2,-1,-1⟩ ⟨-2,-1,-2⟩ ⟨-2,-1,0⟩
    (if rev then (⟨0,4,4,0⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) (if rev then (⟨-8,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (s7_m2_m1_m2 checker rev) (s7_m2_m1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_0_m3_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,-3,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩))) := by
  exact atNamed (table checker rev) 7 ⟨0,-3,-3⟩ ⟨0,-3,-4⟩ ⟨0,-3,-2⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨-4,4,4,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨0,-3,-4⟩ (by decide +kernel)) (s7_0_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_0_m3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,-3,-1⟩ = (if checker then (if rev then (⟨-4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 7 ⟨0,-3,-1⟩ ⟨0,-3,-2⟩ ⟨0,-3,0⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨-4,4,4,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩))) zeroJ (if checker then (if rev then (⟨-4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s7_0_m3_m2 checker rev) (s7_0_m3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_0_m1_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,-1,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,0,8,8⟩) else (⟨0,0,0,0⟩,⟨0,0,8,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,0,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩))) := by
  exact atNamed (table checker rev) 7 ⟨0,-1,-3⟩ ⟨0,-1,-4⟩ ⟨0,-1,-2⟩
    zeroJ (if checker then (if rev then (⟨-4,4,4,4⟩,⟨4,4,-4,4⟩) else (⟨4,4,4,-4⟩,⟨4,-4,4,4⟩)) else (if rev then (⟨4,4,4,-4⟩,⟨4,4,-4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,0,8,8⟩) else (⟨0,0,0,0⟩,⟨0,0,8,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,0,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨0,-1,-4⟩ (by decide +kernel)) (s7_0_m1_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_0_m1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,-1,-1⟩ = (if checker then (if rev then (⟨-8,8,0,0⟩,⟨-8,-8,8,24⟩) else (⟨8,8,0,0⟩,⟨-8,8,-8,24⟩)) else (if rev then (⟨0,8,0,-8⟩,⟨-8,-8,8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩))) := by
  exact atNamed (table checker rev) 7 ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩
    (if checker then (if rev then (⟨-4,4,4,4⟩,⟨4,4,-4,4⟩) else (⟨4,4,4,-4⟩,⟨4,-4,4,4⟩)) else (if rev then (⟨4,4,4,-4⟩,⟨4,4,-4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩))) (if rev then (⟨0,0,0,0⟩,⟨8,-8,-24,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩)) (if checker then (if rev then (⟨-8,8,0,0⟩,⟨-8,-8,8,24⟩) else (⟨8,8,0,0⟩,⟨-8,8,-8,24⟩)) else (if rev then (⟨0,8,0,-8⟩,⟨-8,-8,8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩)))
    (by decide +kernel) (by decide +kernel) (s7_0_m1_m2 checker rev) (s7_0_m1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_2_m3_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,-3,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) := by
  exact atNamed (table checker rev) 7 ⟨2,-3,-3⟩ ⟨2,-3,-4⟩ ⟨2,-3,-2⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨2,-3,-4⟩ (by decide +kernel)) (s7_2_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_2_m3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,-3,-1⟩ = (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-4,0,0,4⟩,⟨0,8,8,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,8,8,0⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩))) := by
  exact atNamed (table checker rev) 7 ⟨2,-3,-1⟩ ⟨2,-3,-2⟩ ⟨2,-3,0⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))) (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-4,0,0,4⟩,⟨0,8,8,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,8,8,0⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩)))
    (by decide +kernel) (by decide +kernel) (s7_2_m3_m2 checker rev) (s7_2_m3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_2_m1_m3 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,-1,-3⟩ = (if rev then (⟨0,0,0,0⟩,⟨8,-4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) := by
  exact atNamed (table checker rev) 7 ⟨2,-1,-3⟩ ⟨2,-1,-4⟩ ⟨2,-1,-2⟩
    zeroJ (if rev then (⟨4,0,0,-4⟩,⟨4,4,4,4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) (if rev then (⟨0,0,0,0⟩,⟨8,-4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 7 ⟨2,-1,-4⟩ (by decide +kernel)) (s7_2_m1_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s8_2_m1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,-1,-1⟩ = (if rev then (⟨0,4,-4,0⟩,⟨0,8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) := by
  exact atNamed (table checker rev) 7 ⟨2,-1,-1⟩ ⟨2,-1,-2⟩ ⟨2,-1,0⟩
    (if rev then (⟨4,0,0,-4⟩,⟨4,4,4,4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) (⟨0,8,8,0⟩,⟨0,0,0,0⟩) (if rev then (⟨0,4,-4,0⟩,⟨0,8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (s7_2_m1_m2 checker rev) (s7_2_m1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m3_m3_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-3,-3,-3⟩ = (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) := by
  exact atNamed (table checker rev) 8 ⟨-3,-3,-3⟩ ⟨-4,-3,-3⟩ ⟨-2,-3,-3⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 8 ⟨-4,-3,-3⟩ (by decide +kernel)) (s8_m2_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m3_m3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-3,-3,-1⟩ = (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) := by
  exact atNamed (table checker rev) 8 ⟨-3,-3,-1⟩ ⟨-4,-3,-1⟩ ⟨-2,-3,-1⟩
    zeroJ (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩) (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 8 ⟨-4,-3,-1⟩ (by decide +kernel)) (s8_m2_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m3_m1_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-3,-1,-3⟩ = (if rev then (⟨0,0,0,0⟩,⟨4,-8,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩)) := by
  exact atNamed (table checker rev) 8 ⟨-3,-1,-3⟩ ⟨-4,-1,-3⟩ ⟨-2,-1,-3⟩
    zeroJ (if rev then (⟨0,0,0,0⟩,⟨8,4,4,0⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) (if rev then (⟨0,0,0,0⟩,⟨4,-8,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 8 ⟨-4,-1,-3⟩ (by decide +kernel)) (s8_m2_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m3_m1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-3,-1,-1⟩ = (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩)) := by
  exact atNamed (table checker rev) 8 ⟨-3,-1,-1⟩ ⟨-4,-1,-1⟩ ⟨-2,-1,-1⟩
    zeroJ (if rev then (⟨-8,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 8 ⟨-4,-1,-1⟩ (by decide +kernel)) (s8_m2_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m1_m3_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,-3,-3⟩ = (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,-3,-3⟩ ⟨-2,-3,-3⟩ ⟨0,-3,-3⟩
    (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩))) (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩)))
    (by decide +kernel) (by decide +kernel) (s8_m2_m3_m3 checker rev) (s8_0_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m1_m3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,-3,-1⟩ = (if checker then (if rev then (⟨0,4,4,0⟩,⟨-4,4,4,4⟩) else (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,-3,-1⟩
    (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩) (if checker then (if rev then (⟨-4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨0,4,4,0⟩,⟨-4,4,4,4⟩) else (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩)))
    (by decide +kernel) (by decide +kernel) (s8_m2_m3_m1 checker rev) (s8_0_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m1_m1_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,-1,-3⟩ = (if checker then (if rev then (⟨-4,8,0,4⟩,⟨0,0,8,-8⟩) else (⟨4,8,0,-4⟩,⟨0,0,-8,-8⟩)) else (if rev then (⟨-4,8,0,4⟩,⟨0,-8,0,-8⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,-1,-3⟩ ⟨-2,-1,-3⟩ ⟨0,-1,-3⟩
    (if rev then (⟨0,0,0,0⟩,⟨8,4,4,0⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,0,8,8⟩) else (⟨0,0,0,0⟩,⟨0,0,8,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,0,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩))) (if checker then (if rev then (⟨-4,8,0,4⟩,⟨0,0,8,-8⟩) else (⟨4,8,0,-4⟩,⟨0,0,-8,-8⟩)) else (if rev then (⟨-4,8,0,4⟩,⟨0,-8,0,-8⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s8_m2_m1_m3 checker rev) (s8_0_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_m1_m1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,-1,-1⟩ = (if checker then (if rev then (⟨-8,12,12,0⟩,⟨-16,16,24,-8⟩) else (⟨-8,-12,-12,0⟩,⟨16,16,24,8⟩)) else (if rev then (⟨-8,12,12,0⟩,⟨-8,16,24,-16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩
    (if rev then (⟨-8,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) (if checker then (if rev then (⟨-8,8,0,0⟩,⟨-8,-8,8,24⟩) else (⟨8,8,0,0⟩,⟨-8,8,-8,24⟩)) else (if rev then (⟨0,8,0,-8⟩,⟨-8,-8,8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩))) (if checker then (if rev then (⟨-8,12,12,0⟩,⟨-16,16,24,-8⟩) else (⟨-8,-12,-12,0⟩,⟨16,16,24,8⟩)) else (if rev then (⟨-8,12,12,0⟩,⟨-8,16,24,-16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩)))
    (by decide +kernel) (by decide +kernel) (s8_m2_m1_m1 checker rev) (s8_0_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_1_m3_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,-3,-3⟩ = (if checker then (if rev then (⟨4,4,4,-4⟩,⟨0,4,4,0⟩) else (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,-3,-3⟩ ⟨0,-3,-3⟩ ⟨2,-3,-3⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) (if checker then (if rev then (⟨4,4,4,-4⟩,⟨0,4,4,0⟩) else (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩)))
    (by decide +kernel) (by decide +kernel) (s8_0_m3_m3 checker rev) (s8_2_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_1_m3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,-3,-1⟩ = (if checker then (if rev then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,-3,-1⟩ ⟨0,-3,-1⟩ ⟨2,-3,-1⟩
    (if checker then (if rev then (⟨-4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-4,0,0,4⟩,⟨0,8,8,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,8,8,0⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩))) (if checker then (if rev then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩)))
    (by decide +kernel) (by decide +kernel) (s8_0_m3_m1 checker rev) (s8_2_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_1_m1_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,-1,-3⟩ = (if checker then (if rev then (⟨0,0,-8,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,0,8,8⟩,⟨4,-8,-8,4⟩)) else (if rev then (⟨0,8,0,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,-1,-3⟩ ⟨0,-1,-3⟩ ⟨2,-1,-3⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,0,8,8⟩) else (⟨0,0,0,0⟩,⟨0,0,8,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,0,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩))) (if rev then (⟨0,0,0,0⟩,⟨8,-4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) (if checker then (if rev then (⟨0,0,-8,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,0,8,8⟩,⟨4,-8,-8,4⟩)) else (if rev then (⟨0,8,0,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩)))
    (by decide +kernel) (by decide +kernel) (s8_0_m1_m3 checker rev) (s8_2_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_1_m1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,-1,-1⟩ = (if checker then (if rev then (⟨0,0,-24,8⟩,⟨8,4,-4,-8⟩) else (⟨0,0,-24,-8⟩,⟨8,-4,4,-8⟩)) else (if rev then (⟨8,0,-24,0⟩,⟨8,4,-4,-8⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩
    (if checker then (if rev then (⟨-8,8,0,0⟩,⟨-8,-8,8,24⟩) else (⟨8,8,0,0⟩,⟨-8,8,-8,24⟩)) else (if rev then (⟨0,8,0,-8⟩,⟨-8,-8,8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩))) (if rev then (⟨0,4,-4,0⟩,⟨0,8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) (if checker then (if rev then (⟨0,0,-24,8⟩,⟨8,4,-4,-8⟩) else (⟨0,0,-24,-8⟩,⟨8,-4,4,-8⟩)) else (if rev then (⟨8,0,-24,0⟩,⟨8,4,-4,-8⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s8_0_m1_m1 checker rev) (s8_2_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_3_m3_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨3,-3,-3⟩ = (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 8 ⟨3,-3,-3⟩ ⟨2,-3,-3⟩ ⟨4,-3,-3⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))) zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s8_2_m3_m3 checker rev) (outside (table checker rev) 8 ⟨4,-3,-3⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_3_m3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨3,-3,-1⟩ = (if checker then (if rev then (⟨12,0,0,-12⟩,⟨0,0,0,0⟩) else (⟨-12,0,0,12⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 8 ⟨3,-3,-1⟩ ⟨2,-3,-1⟩ ⟨4,-3,-1⟩
    (if checker then (if rev then (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-4,0,0,4⟩,⟨0,8,8,0⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨0,8,8,0⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩))) zeroJ (if checker then (if rev then (⟨12,0,0,-12⟩,⟨0,0,0,0⟩) else (⟨-12,0,0,12⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s8_2_m3_m1 checker rev) (outside (table checker rev) 8 ⟨4,-3,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_3_m1_m3 (checker rev : Bool) :
    value (table checker rev) 9 ⟨3,-1,-3⟩ = (if rev then (⟨4,8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 8 ⟨3,-1,-3⟩ ⟨2,-1,-3⟩ ⟨4,-1,-3⟩
    (if rev then (⟨0,0,0,0⟩,⟨8,-4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) zeroJ (if rev then (⟨4,8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (s8_2_m1_m3 checker rev) (outside (table checker rev) 8 ⟨4,-1,-3⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s9_3_m1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨3,-1,-1⟩ = (if rev then (⟨-8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 8 ⟨3,-1,-1⟩ ⟨2,-1,-1⟩ ⟨4,-1,-1⟩
    (if rev then (⟨0,4,-4,0⟩,⟨0,8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) zeroJ (if rev then (⟨-8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (s8_2_m1_m1 checker rev) (outside (table checker rev) 8 ⟨4,-1,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m3_m4_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-3,-4,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-3,-4,-3⟩ ⟨-3,-5,-3⟩ ⟨-3,-3,-3⟩
    zeroJ (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨-3,-5,-3⟩ (by decide +kernel)) (s9_m3_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m3_m4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-3,-4,-1⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨0,12,12,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,12,12,0⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-3,-4,-1⟩ ⟨-3,-5,-1⟩ ⟨-3,-3,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨0,12,12,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,12,12,0⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨-3,-5,-1⟩ (by decide +kernel)) (s9_m3_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m3_m2_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-3,-2,-3⟩ = (if rev then (⟨0,4,4,0⟩,⟨-4,8,0,4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) := by
  exact atNamed (table checker rev) 9 ⟨-3,-2,-3⟩ ⟨-3,-3,-3⟩ ⟨-3,-1,-3⟩
    (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (if rev then (⟨0,0,0,0⟩,⟨4,-8,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩)) (if rev then (⟨0,4,4,0⟩,⟨-4,8,0,4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩))
    (by decide +kernel) (by decide +kernel) (s9_m3_m3_m3 checker rev) (s9_m3_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m3_m2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-3,-2,-1⟩ = (if rev then (⟨12,0,0,-12⟩,⟨8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩)) := by
  exact atNamed (table checker rev) 9 ⟨-3,-2,-1⟩ ⟨-3,-3,-1⟩ ⟨-3,-1,-1⟩
    (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩)) (if rev then (⟨12,0,0,-12⟩,⟨8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (s9_m3_m3_m1 checker rev) (s9_m3_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m1_m4_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,-4,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,-4,-3⟩ ⟨-1,-5,-3⟩ ⟨-1,-3,-3⟩
    zeroJ (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨-1,-5,-3⟩ (by decide +kernel)) (s9_m1_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m1_m4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,-4,-1⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,-4,-1⟩ ⟨-1,-5,-1⟩ ⟨-1,-3,-1⟩
    zeroJ (if checker then (if rev then (⟨0,4,4,0⟩,⟨-4,4,4,4⟩) else (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨-1,-5,-1⟩ (by decide +kernel)) (s9_m1_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m1_m2_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,-2,-3⟩ = (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨-4,8,-8,-4⟩) else (⟨0,4,4,0⟩,⟨4,8,-8,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,8,-8,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,-2,-3⟩ ⟨-1,-3,-3⟩ ⟨-1,-1,-3⟩
    (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩))) (if checker then (if rev then (⟨-4,8,0,4⟩,⟨0,0,8,-8⟩) else (⟨4,8,0,-4⟩,⟨0,0,-8,-8⟩)) else (if rev then (⟨-4,8,0,4⟩,⟨0,-8,0,-8⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩))) (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨-4,8,-8,-4⟩) else (⟨0,4,4,0⟩,⟨4,8,-8,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,8,-8,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (s9_m1_m3_m3 checker rev) (s9_m1_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_m1_m2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,-2,-1⟩ = (if checker then (if rev then (⟨-4,0,0,4⟩,⟨8,28,4,-24⟩) else (⟨4,0,0,-4⟩,⟨8,-28,-4,-24⟩)) else (if rev then (⟨4,0,0,-4⟩,⟨8,20,-4,-24⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩
    (if checker then (if rev then (⟨0,4,4,0⟩,⟨-4,4,4,4⟩) else (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩))) (if checker then (if rev then (⟨-8,12,12,0⟩,⟨-16,16,24,-8⟩) else (⟨-8,-12,-12,0⟩,⟨16,16,24,8⟩)) else (if rev then (⟨-8,12,12,0⟩,⟨-8,16,24,-16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩))) (if checker then (if rev then (⟨-4,0,0,4⟩,⟨8,28,4,-24⟩) else (⟨4,0,0,-4⟩,⟨8,-28,-4,-24⟩)) else (if rev then (⟨4,0,0,-4⟩,⟨8,20,-4,-24⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩)))
    (by decide +kernel) (by decide +kernel) (s9_m1_m3_m1 checker rev) (s9_m1_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_1_m4_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,-4,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,-4,-3⟩ ⟨1,-5,-3⟩ ⟨1,-3,-3⟩
    zeroJ (if checker then (if rev then (⟨4,4,4,-4⟩,⟨0,4,4,0⟩) else (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨1,-5,-3⟩ (by decide +kernel)) (s9_1_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_1_m4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,-4,-1⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,-4,-1⟩ ⟨1,-5,-1⟩ ⟨1,-3,-1⟩
    zeroJ (if checker then (if rev then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨1,-5,-1⟩ (by decide +kernel)) (s9_1_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_1_m2_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,-2,-3⟩ = (if checker then (if rev then (⟨0,4,4,0⟩,⟨4,8,16,12⟩) else (⟨0,4,4,0⟩,⟨4,-8,-16,12⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,-8,-16,-4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,-2,-3⟩ ⟨1,-3,-3⟩ ⟨1,-1,-3⟩
    (if checker then (if rev then (⟨4,4,4,-4⟩,⟨0,4,4,0⟩) else (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,4,4,4⟩,⟨0,-4,-4,0⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩))) (if checker then (if rev then (⟨0,0,-8,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,0,8,8⟩,⟨4,-8,-8,4⟩)) else (if rev then (⟨0,8,0,8⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩))) (if checker then (if rev then (⟨0,4,4,0⟩,⟨4,8,16,12⟩) else (⟨0,4,4,0⟩,⟨4,-8,-16,12⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,-8,-16,-4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩)))
    (by decide +kernel) (by decide +kernel) (s9_1_m3_m3 checker rev) (s9_1_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_1_m2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,-2,-1⟩ = (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-8,-4,12,32⟩) else (⟨-4,0,0,4⟩,⟨8,-4,12,-32⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,12,-4,-32⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩
    (if checker then (if rev then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩)) else (if rev then (⟨-4,-4,-4,4⟩,⟨4,0,0,-4⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩))) (if checker then (if rev then (⟨0,0,-24,8⟩,⟨8,4,-4,-8⟩) else (⟨0,0,-24,-8⟩,⟨8,-4,4,-8⟩)) else (if rev then (⟨8,0,-24,0⟩,⟨8,4,-4,-8⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩))) (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-8,-4,12,32⟩) else (⟨-4,0,0,4⟩,⟨8,-4,12,-32⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,12,-4,-32⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩)))
    (by decide +kernel) (by decide +kernel) (s9_1_m3_m1 checker rev) (s9_1_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_3_m4_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨3,-4,-3⟩ = (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (table checker rev) 9 ⟨3,-4,-3⟩ ⟨3,-5,-3⟩ ⟨3,-3,-3⟩
    zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨3,-5,-3⟩ (by decide +kernel)) (s9_3_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_3_m4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨3,-4,-1⟩ = (if rev then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩)) := by
  exact atNamed (table checker rev) 9 ⟨3,-4,-1⟩ ⟨3,-5,-1⟩ ⟨3,-3,-1⟩
    zeroJ (if checker then (if rev then (⟨12,0,0,-12⟩,⟨0,0,0,0⟩) else (⟨-12,0,0,12⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩))) (if rev then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 9 ⟨3,-5,-1⟩ (by decide +kernel)) (s9_3_m3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_3_m2_m3 (checker rev : Bool) :
    value (table checker rev) 10 ⟨3,-2,-3⟩ = (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨4,8,8,4⟩) else (⟨0,4,4,0⟩,⟨-4,8,8,-4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨3,-2,-3⟩ ⟨3,-3,-3⟩ ⟨3,-1,-3⟩
    (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))) (if rev then (⟨4,8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩)) (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨4,8,8,4⟩) else (⟨0,4,4,0⟩,⟨-4,8,8,-4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩)))
    (by decide +kernel) (by decide +kernel) (s9_3_m3_m3 checker rev) (s9_3_m1_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s10_3_m2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨3,-2,-1⟩ = (if checker then (if rev then (⟨12,0,0,-12⟩,⟨-8,4,-4,8⟩) else (⟨-12,0,0,12⟩,⟨-8,-4,4,8⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨8,-4,4,-8⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩))) := by
  exact atNamed (table checker rev) 9 ⟨3,-2,-1⟩ ⟨3,-3,-1⟩ ⟨3,-1,-1⟩
    (if checker then (if rev then (⟨12,0,0,-12⟩,⟨0,0,0,0⟩) else (⟨-12,0,0,12⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩))) (if rev then (⟨-8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩)) (if checker then (if rev then (⟨12,0,0,-12⟩,⟨-8,4,-4,8⟩) else (⟨-12,0,0,12⟩,⟨-8,-4,4,8⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨8,-4,4,-8⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s9_3_m3_m1 checker rev) (s9_3_m1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m3_m4_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-3,-4,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-3,-4,-4⟩ ⟨-3,-4,-5⟩ ⟨-3,-4,-3⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨-3,-4,-5⟩ (by decide +kernel)) (s10_m3_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m3_m4_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-3,-4,-2⟩ = (if checker then (if rev then (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) else (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩)) else (if rev then (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-3,-4,-2⟩ ⟨-3,-4,-3⟩ ⟨-3,-4,-1⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨0,12,12,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,12,12,0⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩))) (if checker then (if rev then (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) else (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩)) else (if rev then (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩)))
    (by decide +kernel) (by decide +kernel) (s10_m3_m4_m3 checker rev) (s10_m3_m4_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m3_m2_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-3,-2,-4⟩ = (if rev then (⟨0,0,0,0⟩,⟨8,8,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩)) := by
  exact atNamed (table checker rev) 10 ⟨-3,-2,-4⟩ ⟨-3,-2,-5⟩ ⟨-3,-2,-3⟩
    zeroJ (if rev then (⟨0,4,4,0⟩,⟨-4,8,0,4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) (if rev then (⟨0,0,0,0⟩,⟨8,8,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨-3,-2,-5⟩ (by decide +kernel)) (s10_m3_m2_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m3_m2_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-3,-2,-2⟩ = (if rev then (⟨-8,0,0,0⟩,⟨16,-8,0,-16⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩)) := by
  exact atNamed (table checker rev) 10 ⟨-3,-2,-2⟩ ⟨-3,-2,-3⟩ ⟨-3,-2,-1⟩
    (if rev then (⟨0,4,4,0⟩,⟨-4,8,0,4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) (if rev then (⟨12,0,0,-12⟩,⟨8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩)) (if rev then (⟨-8,0,0,0⟩,⟨16,-8,0,-16⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩))
    (by decide +kernel) (by decide +kernel) (s10_m3_m2_m3 checker rev) (s10_m3_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m1_m4_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,-4,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-1,-4,-4⟩ ⟨-1,-4,-5⟩ ⟨-1,-4,-3⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨-1,-4,-5⟩ (by decide +kernel)) (s10_m1_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m1_m4_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,-4,-2⟩ = (if checker then (if rev then (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩) else (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-1,-4,-2⟩ ⟨-1,-4,-3⟩ ⟨-1,-4,-1⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))) (if checker then (if rev then (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩) else (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s10_m1_m4_m3 checker rev) (s10_m1_m4_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m1_m2_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,-2,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,0,8,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,16,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-1,-2,-4⟩ ⟨-1,-2,-5⟩ ⟨-1,-2,-3⟩
    zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨-4,8,-8,-4⟩) else (⟨0,4,4,0⟩,⟨4,8,-8,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,8,-8,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,0,8,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,16,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨-1,-2,-5⟩ (by decide +kernel)) (s10_m1_m2_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_m1_m2_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,-2,-2⟩ = (if rev then (⟨-8,-8,0,-8⟩,⟨24,-8,-24,0⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) := by
  exact atNamed (table checker rev) 10 ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩
    (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨-4,8,-8,-4⟩) else (⟨0,4,4,0⟩,⟨4,8,-8,4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,8,-8,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩))) (if checker then (if rev then (⟨-4,0,0,4⟩,⟨8,28,4,-24⟩) else (⟨4,0,0,-4⟩,⟨8,-28,-4,-24⟩)) else (if rev then (⟨4,0,0,-4⟩,⟨8,20,-4,-24⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩))) (if rev then (⟨-8,-8,0,-8⟩,⟨24,-8,-24,0⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩))
    (by decide +kernel) (by decide +kernel) (s10_m1_m2_m3 checker rev) (s10_m1_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_1_m4_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,-4,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,-4,-4⟩ ⟨1,-4,-5⟩ ⟨1,-4,-3⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨1,-4,-5⟩ (by decide +kernel)) (s10_1_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_1_m4_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,-4,-2⟩ = (if checker then (if rev then (⟨-8,-4,-4,8⟩,⟨-4,8,8,4⟩) else (⟨-8,4,4,8⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨8,-4,-4,-8⟩,⟨-4,-8,-8,4⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,-4,-2⟩ ⟨1,-4,-3⟩ ⟨1,-4,-1⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩))) (if checker then (if rev then (⟨-8,-4,-4,8⟩,⟨-4,8,8,4⟩) else (⟨-8,4,4,8⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨8,-4,-4,-8⟩,⟨-4,-8,-8,4⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (s10_1_m4_m3 checker rev) (s10_1_m4_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_1_m2_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,-2,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,16,-16⟩) else (⟨0,0,0,0⟩,⟨-8,0,16,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,16,0,16⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,-2,-4⟩ ⟨1,-2,-5⟩ ⟨1,-2,-3⟩
    zeroJ (if checker then (if rev then (⟨0,4,4,0⟩,⟨4,8,16,12⟩) else (⟨0,4,4,0⟩,⟨4,-8,-16,12⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,-8,-16,-4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,16,-16⟩) else (⟨0,0,0,0⟩,⟨-8,0,16,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,16,0,16⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨1,-2,-5⟩ (by decide +kernel)) (s10_1_m2_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_1_m2_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,-2,-2⟩ = (if checker then (if rev then (⟨-8,8,-8,16⟩,⟨-8,8,32,-8⟩) else (⟨8,8,-8,-16⟩,⟨-8,-8,-32,-8⟩)) else (if rev then (⟨8,-8,8,-16⟩,⟨8,-8,-32,8⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩
    (if checker then (if rev then (⟨0,4,4,0⟩,⟨4,8,16,12⟩) else (⟨0,4,4,0⟩,⟨4,-8,-16,12⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-12,-8,-16,-4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩))) (if checker then (if rev then (⟨-4,0,0,4⟩,⟨-8,-4,12,32⟩) else (⟨-4,0,0,4⟩,⟨8,-4,12,-32⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,12,-4,-32⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩))) (if checker then (if rev then (⟨-8,8,-8,16⟩,⟨-8,8,32,-8⟩) else (⟨8,8,-8,-16⟩,⟨-8,-8,-32,-8⟩)) else (if rev then (⟨8,-8,8,-16⟩,⟨8,-8,-32,8⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩)))
    (by decide +kernel) (by decide +kernel) (s10_1_m2_m3 checker rev) (s10_1_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_3_m4_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨3,-4,-4⟩ = (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (table checker rev) 10 ⟨3,-4,-4⟩ ⟨3,-4,-5⟩ ⟨3,-4,-3⟩
    zeroJ (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨3,-4,-5⟩ (by decide +kernel)) (s10_3_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_3_m4_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨3,-4,-2⟩ = (if rev then (⟨4,0,0,-4⟩,⟨0,-12,-12,0⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩)) := by
  exact atNamed (table checker rev) 10 ⟨3,-4,-2⟩ ⟨3,-4,-3⟩ ⟨3,-4,-1⟩
    (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if rev then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩)) (if rev then (⟨4,0,0,-4⟩,⟨0,-12,-12,0⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩))
    (by decide +kernel) (by decide +kernel) (s10_3_m4_m3 checker rev) (s10_3_m4_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_3_m2_m4 (checker rev : Bool) :
    value (table checker rev) 11 ⟨3,-2,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,-8,0,-8⟩) else (⟨0,0,0,0⟩,⟨8,8,0,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,0,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨3,-2,-4⟩ ⟨3,-2,-5⟩ ⟨3,-2,-3⟩
    zeroJ (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨4,8,8,4⟩) else (⟨0,4,4,0⟩,⟨-4,8,8,-4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,-8,0,-8⟩) else (⟨0,0,0,0⟩,⟨8,8,0,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,0,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 10 ⟨3,-2,-5⟩ (by decide +kernel)) (s10_3_m2_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s11_3_m2_m2 (checker rev : Bool) :
    value (table checker rev) 11 ⟨3,-2,-2⟩ = (if checker then (if rev then (⟨-8,0,-8,8⟩,⟨16,8,8,-8⟩) else (⟨-8,0,8,8⟩,⟨-16,8,8,8⟩)) else (if rev then (⟨8,0,8,-8⟩,⟨-16,-8,-8,8⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨3,-2,-2⟩ ⟨3,-2,-3⟩ ⟨3,-2,-1⟩
    (if checker then (if rev then (⟨0,-4,-4,0⟩,⟨4,8,8,4⟩) else (⟨0,4,4,0⟩,⟨-4,8,8,-4⟩)) else (if rev then (⟨0,4,4,0⟩,⟨-4,-8,-8,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩))) (if checker then (if rev then (⟨12,0,0,-12⟩,⟨-8,4,-4,8⟩) else (⟨-12,0,0,12⟩,⟨-8,-4,4,8⟩)) else (if rev then (⟨-12,0,0,12⟩,⟨8,-4,4,-8⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩))) (if checker then (if rev then (⟨-8,0,-8,8⟩,⟨16,8,8,-8⟩) else (⟨-8,0,8,8⟩,⟨-16,8,8,8⟩)) else (if rev then (⟨8,0,8,-8⟩,⟨-16,-8,-8,8⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s10_3_m2_m3 checker rev) (s10_3_m2_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_m2_m4_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨-2,-4,-4⟩ = (if checker then (if rev then (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩) else (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩))) := by
  exact atNamed (table checker rev) 11 ⟨-2,-4,-4⟩ ⟨-3,-4,-4⟩ ⟨-1,-4,-4⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))) (if checker then (if rev then (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩) else (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m3_m4_m4 checker rev) (s11_m1_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_m2_m4_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨-2,-4,-2⟩ = (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩) else (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩)) else (if rev then (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩))) := by
  exact atNamed (table checker rev) 11 ⟨-2,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨-1,-4,-2⟩
    (if checker then (if rev then (⟨0,4,4,0⟩,⟨-12,0,0,12⟩) else (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩)) else (if rev then (⟨0,-4,-4,0⟩,⟨12,0,0,-12⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩))) (if checker then (if rev then (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩) else (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩))) (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩) else (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩)) else (if rev then (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m3_m4_m2 checker rev) (s11_m1_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_m2_m2_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨-2,-2,-4⟩ = (if checker then (if rev then (⟨-8,8,0,8⟩,⟨0,-8,8,8⟩) else (⟨-8,-8,0,8⟩,⟨0,-8,8,-8⟩)) else (if rev then (⟨-8,8,0,8⟩,⟨16,-8,8,-8⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩))) := by
  exact atNamed (table checker rev) 11 ⟨-2,-2,-4⟩ ⟨-3,-2,-4⟩ ⟨-1,-2,-4⟩
    (if rev then (⟨0,0,0,0⟩,⟨8,8,8,0⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩)) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,0,8,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,16,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩))) (if checker then (if rev then (⟨-8,8,0,8⟩,⟨0,-8,8,8⟩) else (⟨-8,-8,0,8⟩,⟨0,-8,8,-8⟩)) else (if rev then (⟨-8,8,0,8⟩,⟨16,-8,8,-8⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m3_m2_m4 checker rev) (s11_m1_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_m2_m2_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨-2,-2,-2⟩ = (if rev then (⟨0,16,16,0⟩,⟨-16,-32,0,16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩)) := by
  exact atNamed (table checker rev) 11 ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩
    (if rev then (⟨-8,0,0,0⟩,⟨16,-8,0,-16⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩)) (if rev then (⟨-8,-8,0,-8⟩,⟨24,-8,-24,0⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) (if rev then (⟨0,16,16,0⟩,⟨-16,-32,0,16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩))
    (by decide +kernel) (by decide +kernel) (s11_m3_m2_m2 checker rev) (s11_m1_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_0_m4_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,-4,-4⟩ = (if checker then (if rev then (⟨-8,4,4,8⟩,⟨4,-8,-8,-4⟩) else (⟨-8,-4,-4,8⟩,⟨-4,-8,-8,4⟩)) else (if rev then (⟨-8,-4,-4,8⟩,⟨4,8,8,-4⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩))) := by
  exact atNamed (table checker rev) 11 ⟨0,-4,-4⟩ ⟨-1,-4,-4⟩ ⟨1,-4,-4⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨4,8,8,-4⟩) else (⟨0,0,0,0⟩,⟨-4,8,8,4⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩))) (if checker then (if rev then (⟨-8,4,4,8⟩,⟨4,-8,-8,-4⟩) else (⟨-8,-4,-4,8⟩,⟨-4,-8,-8,4⟩)) else (if rev then (⟨-8,-4,-4,8⟩,⟨4,8,8,-4⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m1_m4_m4 checker rev) (s11_1_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_0_m4_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,-4,-2⟩ = zeroJ := by
  exact atNamed (table checker rev) 11 ⟨0,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨1,-4,-2⟩
    (if checker then (if rev then (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩) else (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨4,-8,-8,-4⟩,⟨8,4,4,-8⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩))) (if checker then (if rev then (⟨-8,-4,-4,8⟩,⟨-4,8,8,4⟩) else (⟨-8,4,4,8⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨8,-4,-4,-8⟩,⟨-4,-8,-8,4⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩))) zeroJ
    (by decide +kernel) (by decide +kernel) (s11_m1_m4_m2 checker rev) (s11_1_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_0_m2_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,-2,-4⟩ = (if checker then (if rev then (⟨0,8,-8,-8⟩,⟨0,-8,-16,-16⟩) else (⟨0,8,-8,8⟩,⟨0,8,16,-16⟩)) else (if rev then (⟨-16,8,-8,8⟩,⟨16,8,16,0⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩))) := by
  exact atNamed (table checker rev) 11 ⟨0,-2,-4⟩ ⟨-1,-2,-4⟩ ⟨1,-2,-4⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,0,8,8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,16,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,16,-16⟩) else (⟨0,0,0,0⟩,⟨-8,0,16,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,16,0,16⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩))) (if checker then (if rev then (⟨0,8,-8,-8⟩,⟨0,-8,-16,-16⟩) else (⟨0,8,-8,8⟩,⟨0,8,16,-16⟩)) else (if rev then (⟨-16,8,-8,8⟩,⟨16,8,16,0⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m1_m2_m4 checker rev) (s11_1_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_0_m2_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,-2,-2⟩ = (if checker then (if rev then (⟨0,16,0,-32⟩,⟨0,16,-16,-16⟩) else (⟨0,-16,0,-32⟩,⟨0,16,-16,16⟩)) else (if rev then (⟨0,16,0,-32⟩,⟨0,-16,16,16⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩))) := by
  exact atNamed (table checker rev) 11 ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩
    (if rev then (⟨-8,-8,0,-8⟩,⟨24,-8,-24,0⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) (if checker then (if rev then (⟨-8,8,-8,16⟩,⟨-8,8,32,-8⟩) else (⟨8,8,-8,-16⟩,⟨-8,-8,-32,-8⟩)) else (if rev then (⟨8,-8,8,-16⟩,⟨8,-8,-32,8⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩))) (if checker then (if rev then (⟨0,16,0,-32⟩,⟨0,16,-16,-16⟩) else (⟨0,-16,0,-32⟩,⟨0,16,-16,16⟩)) else (if rev then (⟨0,16,0,-32⟩,⟨0,-16,16,16⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩)))
    (by decide +kernel) (by decide +kernel) (s11_m1_m2_m2 checker rev) (s11_1_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_2_m4_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨2,-4,-4⟩ = (if checker then (if rev then (⟨-4,8,8,4⟩,⟨0,4,4,0⟩) else (⟨4,8,8,-4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,-8,-8,4⟩,⟨0,4,4,0⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩))) := by
  exact atNamed (table checker rev) 11 ⟨2,-4,-4⟩ ⟨1,-4,-4⟩ ⟨3,-4,-4⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩))) (if rev then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if checker then (if rev then (⟨-4,8,8,4⟩,⟨0,4,4,0⟩) else (⟨4,8,8,-4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,-8,-8,4⟩,⟨0,4,4,0⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (s11_1_m4_m4 checker rev) (s11_3_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_2_m4_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨2,-4,-2⟩ = (if checker then (if rev then (⟨-16,-8,-8,16⟩,⟨-8,0,0,8⟩) else (⟨-16,8,8,16⟩,⟨8,0,0,-8⟩)) else (if rev then (⟨16,-8,-8,-16⟩,⟨-8,0,0,8⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩))) := by
  exact atNamed (table checker rev) 11 ⟨2,-4,-2⟩ ⟨1,-4,-2⟩ ⟨3,-4,-2⟩
    (if checker then (if rev then (⟨-8,-4,-4,8⟩,⟨-4,8,8,4⟩) else (⟨-8,4,4,8⟩,⟨4,8,8,-4⟩)) else (if rev then (⟨8,-4,-4,-8⟩,⟨-4,-8,-8,4⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩))) (if rev then (⟨4,0,0,-4⟩,⟨0,-12,-12,0⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩)) (if checker then (if rev then (⟨-16,-8,-8,16⟩,⟨-8,0,0,8⟩) else (⟨-16,8,8,16⟩,⟨8,0,0,-8⟩)) else (if rev then (⟨16,-8,-8,-16⟩,⟨-8,0,0,8⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s11_1_m4_m2 checker rev) (s11_3_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_2_m2_m4 (checker rev : Bool) :
    value (table checker rev) 12 ⟨2,-2,-4⟩ = (if checker then (if rev then (⟨0,8,16,16⟩,⟨-8,-8,-8,0⟩) else (⟨0,-8,-16,16⟩,⟨8,-8,-8,0⟩)) else (if rev then (⟨-16,-8,-16,0⟩,⟨8,8,8,0⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩))) := by
  exact atNamed (table checker rev) 11 ⟨2,-2,-4⟩ ⟨1,-2,-4⟩ ⟨3,-2,-4⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,0,16,-16⟩) else (⟨0,0,0,0⟩,⟨-8,0,16,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,16,0,16⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,-8,0,-8⟩) else (⟨0,0,0,0⟩,⟨8,8,0,-8⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,0,8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩))) (if checker then (if rev then (⟨0,8,16,16⟩,⟨-8,-8,-8,0⟩) else (⟨0,-8,-16,16⟩,⟨8,-8,-8,0⟩)) else (if rev then (⟨-16,-8,-16,0⟩,⟨8,8,8,0⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩)))
    (by decide +kernel) (by decide +kernel) (s11_1_m2_m4 checker rev) (s11_3_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s12_2_m2_m2 (checker rev : Bool) :
    value (table checker rev) 12 ⟨2,-2,-2⟩ = (if checker then (if rev then (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩) else (⟨16,0,0,-48⟩,⟨0,16,16,0⟩)) else (if rev then (⟨16,0,0,-48⟩,⟨0,16,16,0⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩))) := by
  exact atNamed (table checker rev) 11 ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩
    (if checker then (if rev then (⟨-8,8,-8,16⟩,⟨-8,8,32,-8⟩) else (⟨8,8,-8,-16⟩,⟨-8,-8,-32,-8⟩)) else (if rev then (⟨8,-8,8,-16⟩,⟨8,-8,-32,8⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩))) (if checker then (if rev then (⟨-8,0,-8,8⟩,⟨16,8,8,-8⟩) else (⟨-8,0,8,8⟩,⟨-16,8,8,8⟩)) else (if rev then (⟨8,0,8,-8⟩,⟨-16,-8,-8,8⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩))) (if checker then (if rev then (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩) else (⟨16,0,0,-48⟩,⟨0,16,16,0⟩)) else (if rev then (⟨16,0,0,-48⟩,⟨0,16,16,0⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩)))
    (by decide +kernel) (by decide +kernel) (s11_1_m2_m2 checker rev) (s11_3_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_m2_m5_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨-2,-5,-4⟩ = (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) := by
  exact atNamed (table checker rev) 12 ⟨-2,-5,-4⟩ ⟨-2,-6,-4⟩ ⟨-2,-4,-4⟩
    zeroJ (if checker then (if rev then (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩) else (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩))) (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨-2,-6,-4⟩ (by decide +kernel)) (s12_m2_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_m2_m5_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨-2,-5,-2⟩ = (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) := by
  exact atNamed (table checker rev) 12 ⟨-2,-5,-2⟩ ⟨-2,-6,-2⟩ ⟨-2,-4,-2⟩
    zeroJ (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩) else (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩)) else (if rev then (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩))) (⟨0,0,0,0⟩,⟨-16,0,0,16⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨-2,-6,-2⟩ (by decide +kernel)) (s12_m2_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_m2_m3_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨-2,-3,-4⟩ = (if checker then (if rev then (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩) else (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩))) := by
  exact atNamed (table checker rev) 12 ⟨-2,-3,-4⟩ ⟨-2,-4,-4⟩ ⟨-2,-2,-4⟩
    (if checker then (if rev then (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩) else (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩)) else (if rev then (⟨-4,0,0,4⟩,⟨8,4,4,-8⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩))) (if checker then (if rev then (⟨-8,8,0,8⟩,⟨0,-8,8,8⟩) else (⟨-8,-8,0,8⟩,⟨0,-8,8,-8⟩)) else (if rev then (⟨-8,8,0,8⟩,⟨16,-8,8,-8⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩))) (if checker then (if rev then (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩) else (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩)))
    (by decide +kernel) (by decide +kernel) (s12_m2_m4_m4 checker rev) (s12_m2_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_m2_m3_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨-2,-3,-2⟩ = (if checker then (if rev then (⟨-16,-16,-16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,16,16,16⟩,⟨32,32,32,0⟩)) else (if rev then (⟨-16,16,16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩))) := by
  exact atNamed (table checker rev) 12 ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩
    (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩) else (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩)) else (if rev then (⟨0,8,8,0⟩,⟨8,-16,-16,-8⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩))) (if rev then (⟨0,16,16,0⟩,⟨-16,-32,0,16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩)) (if checker then (if rev then (⟨-16,-16,-16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,16,16,16⟩,⟨32,32,32,0⟩)) else (if rev then (⟨-16,16,16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩)))
    (by decide +kernel) (by decide +kernel) (s12_m2_m4_m2 checker rev) (s12_m2_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_0_m5_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨0,-5,-4⟩ = (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (if rev then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩))) := by
  exact atNamed (table checker rev) 12 ⟨0,-5,-4⟩ ⟨0,-6,-4⟩ ⟨0,-4,-4⟩
    zeroJ (if checker then (if rev then (⟨-8,4,4,8⟩,⟨4,-8,-8,-4⟩) else (⟨-8,-4,-4,8⟩,⟨-4,-8,-8,4⟩)) else (if rev then (⟨-8,-4,-4,8⟩,⟨4,8,8,-4⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩))) (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (if rev then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨0,-6,-4⟩ (by decide +kernel)) (s12_0_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_0_m5_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨0,-5,-2⟩ = zeroJ := by
  exact atNamed (table checker rev) 12 ⟨0,-5,-2⟩ ⟨0,-6,-2⟩ ⟨0,-4,-2⟩
    zeroJ zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨0,-6,-2⟩ (by decide +kernel)) (s12_0_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_0_m3_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨0,-3,-4⟩ = (if checker then (if rev then (⟨0,8,8,0⟩,⟨-8,8,-24,8⟩) else (⟨0,-8,-8,0⟩,⟨8,8,-24,-8⟩)) else (if rev then (⟨-16,0,0,16⟩,⟨-8,-8,-8,-8⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩))) := by
  exact atNamed (table checker rev) 12 ⟨0,-3,-4⟩ ⟨0,-4,-4⟩ ⟨0,-2,-4⟩
    (if checker then (if rev then (⟨-8,4,4,8⟩,⟨4,-8,-8,-4⟩) else (⟨-8,-4,-4,8⟩,⟨-4,-8,-8,4⟩)) else (if rev then (⟨-8,-4,-4,8⟩,⟨4,8,8,-4⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩))) (if checker then (if rev then (⟨0,8,-8,-8⟩,⟨0,-8,-16,-16⟩) else (⟨0,8,-8,8⟩,⟨0,8,16,-16⟩)) else (if rev then (⟨-16,8,-8,8⟩,⟨16,8,16,0⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩))) (if checker then (if rev then (⟨0,8,8,0⟩,⟨-8,8,-24,8⟩) else (⟨0,-8,-8,0⟩,⟨8,8,-24,-8⟩)) else (if rev then (⟨-16,0,0,16⟩,⟨-8,-8,-8,-8⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩)))
    (by decide +kernel) (by decide +kernel) (s12_0_m4_m4 checker rev) (s12_0_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_0_m3_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨0,-3,-2⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,16,-16,-16⟩) else (⟨0,0,0,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,16,16,-48⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩))) := by
  exact atNamed (table checker rev) 12 ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩
    zeroJ (if checker then (if rev then (⟨0,16,0,-32⟩,⟨0,16,-16,-16⟩) else (⟨0,-16,0,-32⟩,⟨0,16,-16,16⟩)) else (if rev then (⟨0,16,0,-32⟩,⟨0,-16,16,16⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,16,-16,-16⟩) else (⟨0,0,0,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,16,16,-48⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩)))
    (by decide +kernel) (by decide +kernel) (s12_0_m4_m2 checker rev) (s12_0_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_2_m5_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨2,-5,-4⟩ = (if checker then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) := by
  exact atNamed (table checker rev) 12 ⟨2,-5,-4⟩ ⟨2,-6,-4⟩ ⟨2,-4,-4⟩
    zeroJ (if checker then (if rev then (⟨-4,8,8,4⟩,⟨0,4,4,0⟩) else (⟨4,8,8,-4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,-8,-8,4⟩,⟨0,4,4,0⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩))) (if checker then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨2,-6,-4⟩ (by decide +kernel)) (s12_2_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_2_m5_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨2,-5,-2⟩ = (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩)) := by
  exact atNamed (table checker rev) 12 ⟨2,-5,-2⟩ ⟨2,-6,-2⟩ ⟨2,-4,-2⟩
    zeroJ (if checker then (if rev then (⟨-16,-8,-8,16⟩,⟨-8,0,0,8⟩) else (⟨-16,8,8,16⟩,⟨8,0,0,-8⟩)) else (if rev then (⟨16,-8,-8,-16⟩,⟨-8,0,0,8⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩))) (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 12 ⟨2,-6,-2⟩ (by decide +kernel)) (s12_2_m4_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_2_m3_m4 (checker rev : Bool) :
    value (table checker rev) 13 ⟨2,-3,-4⟩ = (if checker then (if rev then (⟨8,8,8,-8⟩,⟨-8,16,16,24⟩) else (⟨-8,8,8,8⟩,⟨-8,-16,-16,24⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-8,-16,-16,-8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩))) := by
  exact atNamed (table checker rev) 12 ⟨2,-3,-4⟩ ⟨2,-4,-4⟩ ⟨2,-2,-4⟩
    (if checker then (if rev then (⟨-4,8,8,4⟩,⟨0,4,4,0⟩) else (⟨4,8,8,-4⟩,⟨0,-4,-4,0⟩)) else (if rev then (⟨-4,-8,-8,4⟩,⟨0,4,4,0⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩))) (if checker then (if rev then (⟨0,8,16,16⟩,⟨-8,-8,-8,0⟩) else (⟨0,-8,-16,16⟩,⟨8,-8,-8,0⟩)) else (if rev then (⟨-16,-8,-16,0⟩,⟨8,8,8,0⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩))) (if checker then (if rev then (⟨8,8,8,-8⟩,⟨-8,16,16,24⟩) else (⟨-8,8,8,8⟩,⟨-8,-16,-16,24⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-8,-16,-16,-8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s12_2_m4_m4 checker rev) (s12_2_m2_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s13_2_m3_m2 (checker rev : Bool) :
    value (table checker rev) 13 ⟨2,-3,-2⟩ = (if checker then (if rev then (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩) else (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩)) else (if rev then (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩))) := by
  exact atNamed (table checker rev) 12 ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩
    (if checker then (if rev then (⟨-16,-8,-8,16⟩,⟨-8,0,0,8⟩) else (⟨-16,8,8,16⟩,⟨8,0,0,-8⟩)) else (if rev then (⟨16,-8,-8,-16⟩,⟨-8,0,0,8⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩))) (if checker then (if rev then (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩) else (⟨16,0,0,-48⟩,⟨0,16,16,0⟩)) else (if rev then (⟨16,0,0,-48⟩,⟨0,16,16,0⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩))) (if checker then (if rev then (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩) else (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩)) else (if rev then (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩)))
    (by decide +kernel) (by decide +kernel) (s12_2_m4_m2 checker rev) (s12_2_m2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_m2_m5_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨-2,-5,-5⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) := by
  exact atNamed (table checker rev) 13 ⟨-2,-5,-5⟩ ⟨-2,-5,-6⟩ ⟨-2,-5,-4⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨-2,-5,-6⟩ (by decide +kernel)) (s13_m2_m5_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_m2_m5_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨-2,-5,-3⟩ = (⟨8,0,0,-8⟩,⟨0,16,16,0⟩) := by
  exact atNamed (table checker rev) 13 ⟨-2,-5,-3⟩ ⟨-2,-5,-4⟩ ⟨-2,-5,-2⟩
    (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) (⟨8,0,0,-8⟩,⟨0,16,16,0⟩)
    (by decide +kernel) (by decide +kernel) (s13_m2_m5_m4 checker rev) (s13_m2_m5_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_m2_m3_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨-2,-3,-5⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩) else (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩))) := by
  exact atNamed (table checker rev) 13 ⟨-2,-3,-5⟩ ⟨-2,-3,-6⟩ ⟨-2,-3,-4⟩
    zeroJ (if checker then (if rev then (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩) else (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩) else (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨-2,-3,-6⟩ (by decide +kernel)) (s13_m2_m3_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_m2_m3_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨-2,-3,-3⟩ = (if checker then (if rev then (⟨0,-24,-8,0⟩,⟨16,16,-16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,-24,-8,0⟩,⟨16,48,16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩))) := by
  exact atNamed (table checker rev) 13 ⟨-2,-3,-3⟩ ⟨-2,-3,-4⟩ ⟨-2,-3,-2⟩
    (if checker then (if rev then (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩) else (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨-16,-8,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩))) (if checker then (if rev then (⟨-16,-16,-16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,16,16,16⟩,⟨32,32,32,0⟩)) else (if rev then (⟨-16,16,16,16⟩,⟨-32,32,32,0⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩))) (if checker then (if rev then (⟨0,-24,-8,0⟩,⟨16,16,-16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,-24,-8,0⟩,⟨16,48,16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩)))
    (by decide +kernel) (by decide +kernel) (s13_m2_m3_m4 checker rev) (s13_m2_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_0_m5_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨0,-5,-5⟩ = (if checker then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))) := by
  exact atNamed (table checker rev) 13 ⟨0,-5,-5⟩ ⟨0,-5,-6⟩ ⟨0,-5,-4⟩
    zeroJ (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (if rev then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩))) (if checker then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨0,-5,-6⟩ (by decide +kernel)) (s13_0_m5_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_0_m5_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨0,-5,-3⟩ = (if checker then (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) else (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 13 ⟨0,-5,-3⟩ ⟨0,-5,-4⟩ ⟨0,-5,-2⟩
    (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (if rev then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩))) zeroJ (if checker then (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) else (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (s13_0_m5_m4 checker rev) (s13_0_m5_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_0_m3_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨0,-3,-5⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,16,16,24⟩) else (⟨0,0,0,0⟩,⟨8,-16,-16,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,8,-8,24⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩))) := by
  exact atNamed (table checker rev) 13 ⟨0,-3,-5⟩ ⟨0,-3,-6⟩ ⟨0,-3,-4⟩
    zeroJ (if checker then (if rev then (⟨0,8,8,0⟩,⟨-8,8,-24,8⟩) else (⟨0,-8,-8,0⟩,⟨8,8,-24,-8⟩)) else (if rev then (⟨-16,0,0,16⟩,⟨-8,-8,-8,-8⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,16,16,24⟩) else (⟨0,0,0,0⟩,⟨8,-16,-16,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,8,-8,24⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨0,-3,-6⟩ (by decide +kernel)) (s13_0_m3_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_0_m3_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨0,-3,-3⟩ = (if checker then (if rev then (⟨-8,0,0,-24⟩,⟨16,-16,-16,16⟩) else (⟨-8,0,0,-24⟩,⟨-16,-16,-16,-16⟩)) else (if rev then (⟨-8,-8,8,8⟩,⟨16,16,-48,-16⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩))) := by
  exact atNamed (table checker rev) 13 ⟨0,-3,-3⟩ ⟨0,-3,-4⟩ ⟨0,-3,-2⟩
    (if checker then (if rev then (⟨0,8,8,0⟩,⟨-8,8,-24,8⟩) else (⟨0,-8,-8,0⟩,⟨8,8,-24,-8⟩)) else (if rev then (⟨-16,0,0,16⟩,⟨-8,-8,-8,-8⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,16,-16,-16⟩) else (⟨0,0,0,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,16,16,-48⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩))) (if checker then (if rev then (⟨-8,0,0,-24⟩,⟨16,-16,-16,16⟩) else (⟨-8,0,0,-24⟩,⟨-16,-16,-16,-16⟩)) else (if rev then (⟨-8,-8,8,8⟩,⟨16,16,-48,-16⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩)))
    (by decide +kernel) (by decide +kernel) (s13_0_m3_m4 checker rev) (s13_0_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_2_m5_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨2,-5,-5⟩ = (if checker then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (table checker rev) 13 ⟨2,-5,-5⟩ ⟨2,-5,-6⟩ ⟨2,-5,-4⟩
    zeroJ (if checker then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if checker then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨2,-5,-6⟩ (by decide +kernel)) (s13_2_m5_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_2_m5_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨2,-5,-3⟩ = (if checker then (⟨-8,0,0,8⟩,⟨0,16,16,0⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩)) := by
  exact atNamed (table checker rev) 13 ⟨2,-5,-3⟩ ⟨2,-5,-4⟩ ⟨2,-5,-2⟩
    (if checker then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if checker then (⟨0,0,0,0⟩,⟨-16,0,0,16⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩)) (if checker then (⟨-8,0,0,8⟩,⟨0,16,16,0⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩))
    (by decide +kernel) (by decide +kernel) (s13_2_m5_m4 checker rev) (s13_2_m5_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_2_m3_m5 (checker rev : Bool) :
    value (table checker rev) 14 ⟨2,-3,-5⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,16,32,-24⟩) else (⟨0,0,0,0⟩,⟨-24,16,32,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,16,0,24⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩))) := by
  exact atNamed (table checker rev) 13 ⟨2,-3,-5⟩ ⟨2,-3,-6⟩ ⟨2,-3,-4⟩
    zeroJ (if checker then (if rev then (⟨8,8,8,-8⟩,⟨-8,16,16,24⟩) else (⟨-8,8,8,8⟩,⟨-8,-16,-16,24⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-8,-16,-16,-8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,16,32,-24⟩) else (⟨0,0,0,0⟩,⟨-24,16,32,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,16,0,24⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 13 ⟨2,-3,-6⟩ (by decide +kernel)) (s13_2_m3_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s14_2_m3_m3 (checker rev : Bool) :
    value (table checker rev) 14 ⟨2,-3,-3⟩ = (if checker then (if rev then (⟨-8,0,-16,8⟩,⟨-16,48,80,16⟩) else (⟨8,0,-16,-8⟩,⟨-16,-48,-80,16⟩)) else (if rev then (⟨8,0,16,-8⟩,⟨-16,-48,-80,16⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩))) := by
  exact atNamed (table checker rev) 13 ⟨2,-3,-3⟩ ⟨2,-3,-4⟩ ⟨2,-3,-2⟩
    (if checker then (if rev then (⟨8,8,8,-8⟩,⟨-8,16,16,24⟩) else (⟨-8,8,8,8⟩,⟨-8,-16,-16,24⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-8,-16,-16,-8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩))) (if checker then (if rev then (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩) else (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩)) else (if rev then (⟨-16,-16,-16,16⟩,⟨32,0,0,-64⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩))) (if checker then (if rev then (⟨-8,0,-16,8⟩,⟨-16,48,80,16⟩) else (⟨8,0,-16,-8⟩,⟨-16,-48,-80,16⟩)) else (if rev then (⟨8,0,16,-8⟩,⟨-16,-48,-80,16⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩)))
    (by decide +kernel) (by decide +kernel) (s13_2_m3_m4 checker rev) (s13_2_m3_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_m1_m5_m5 (checker rev : Bool) :
    value (table checker rev) 15 ⟨-1,-5,-5⟩ = (if checker then (⟨0,-8,-8,0⟩,⟨16,0,0,-16⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩))) := by
  exact atNamed (table checker rev) 14 ⟨-1,-5,-5⟩ ⟨-2,-5,-5⟩ ⟨0,-5,-5⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) (if checker then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))) (if checker then (⟨0,-8,-8,0⟩,⟨16,0,0,-16⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩)))
    (by decide +kernel) (by decide +kernel) (s14_m2_m5_m5 checker rev) (s14_0_m5_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_m1_m5_m3 (checker rev : Bool) :
    value (table checker rev) 15 ⟨-1,-5,-3⟩ = (if checker then (⟨-8,0,0,8⟩,⟨0,-16,-16,0⟩) else (if rev then (⟨-8,0,0,8⟩,⟨8,0,0,-8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) := by
  exact atNamed (table checker rev) 14 ⟨-1,-5,-3⟩ ⟨-2,-5,-3⟩ ⟨0,-5,-3⟩
    (⟨8,0,0,-8⟩,⟨0,16,16,0⟩) (if checker then (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) else (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))) (if checker then (⟨-8,0,0,8⟩,⟨0,-16,-16,0⟩) else (if rev then (⟨-8,0,0,8⟩,⟨8,0,0,-8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)))
    (by decide +kernel) (by decide +kernel) (s14_m2_m5_m3 checker rev) (s14_0_m5_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_m1_m3_m5 (checker rev : Bool) :
    value (table checker rev) 15 ⟨-1,-3,-5⟩ = (if checker then (if rev then (⟨-8,16,16,-8⟩,⟨16,-8,24,-16⟩) else (⟨-8,-16,-16,-8⟩,⟨-16,-8,24,16⟩)) else (if rev then (⟨-8,-16,-16,-8⟩,⟨8,24,24,8⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩))) := by
  exact atNamed (table checker rev) 14 ⟨-1,-3,-5⟩ ⟨-2,-3,-5⟩ ⟨0,-3,-5⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩) else (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-16,8,-8,16⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,16,16,24⟩) else (⟨0,0,0,0⟩,⟨8,-16,-16,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,8,-8,24⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩))) (if checker then (if rev then (⟨-8,16,16,-8⟩,⟨16,-8,24,-16⟩) else (⟨-8,-16,-16,-8⟩,⟨-16,-8,24,16⟩)) else (if rev then (⟨-8,-16,-16,-8⟩,⟨8,24,24,8⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s14_m2_m3_m5 checker rev) (s14_0_m3_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_m1_m3_m3 (checker rev : Bool) :
    value (table checker rev) 15 ⟨-1,-3,-3⟩ = (if checker then (if rev then (⟨-16,-8,8,-16⟩,⟨-24,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨-24,16,-16,-8⟩)) else (if rev then (⟨-48,-8,8,16⟩,⟨8,-24,-8,56⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩))) := by
  exact atNamed (table checker rev) 14 ⟨-1,-3,-3⟩ ⟨-2,-3,-3⟩ ⟨0,-3,-3⟩
    (if checker then (if rev then (⟨0,-24,-8,0⟩,⟨16,16,-16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-16,16,-16⟩)) else (if rev then (⟨0,-24,-8,0⟩,⟨16,48,16,-16⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩))) (if checker then (if rev then (⟨-8,0,0,-24⟩,⟨16,-16,-16,16⟩) else (⟨-8,0,0,-24⟩,⟨-16,-16,-16,-16⟩)) else (if rev then (⟨-8,-8,8,8⟩,⟨16,16,-48,-16⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩))) (if checker then (if rev then (⟨-16,-8,8,-16⟩,⟨-24,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨-24,16,-16,-8⟩)) else (if rev then (⟨-48,-8,8,16⟩,⟨8,-24,-8,56⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩)))
    (by decide +kernel) (by decide +kernel) (s14_m2_m3_m3 checker rev) (s14_0_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_1_m5_m5 (checker rev : Bool) :
    value (table checker rev) 15 ⟨1,-5,-5⟩ = (if checker then (⟨-16,0,0,16⟩,⟨0,-8,-8,0⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩))) := by
  exact atNamed (table checker rev) 14 ⟨1,-5,-5⟩ ⟨0,-5,-5⟩ ⟨2,-5,-5⟩
    (if checker then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))) (if checker then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) (if checker then (⟨-16,0,0,16⟩,⟨0,-8,-8,0⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩)))
    (by decide +kernel) (by decide +kernel) (s14_0_m5_m5 checker rev) (s14_2_m5_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_1_m5_m3 (checker rev : Bool) :
    value (table checker rev) 15 ⟨1,-5,-3⟩ = (if checker then (⟨0,-16,-16,0⟩,⟨8,0,0,-8⟩) else (if rev then (⟨8,0,0,-8⟩,⟨-8,0,0,8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) := by
  exact atNamed (table checker rev) 14 ⟨1,-5,-3⟩ ⟨0,-5,-3⟩ ⟨2,-5,-3⟩
    (if checker then (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) else (if rev then (⟨8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))) (if checker then (⟨-8,0,0,8⟩,⟨0,16,16,0⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩)) (if checker then (⟨0,-16,-16,0⟩,⟨8,0,0,-8⟩) else (if rev then (⟨8,0,0,-8⟩,⟨-8,0,0,8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)))
    (by decide +kernel) (by decide +kernel) (s14_0_m5_m3 checker rev) (s14_2_m5_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_1_m3_m5 (checker rev : Bool) :
    value (table checker rev) 15 ⟨1,-3,-5⟩ = (if checker then (if rev then (⟨-16,8,-24,16⟩,⟨16,-24,-24,-32⟩) else (⟨16,8,-24,-16⟩,⟨16,24,24,-32⟩)) else (if rev then (⟨-8,-24,-24,-8⟩,⟨16,24,24,0⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩))) := by
  exact atNamed (table checker rev) 14 ⟨1,-3,-5⟩ ⟨0,-3,-5⟩ ⟨2,-3,-5⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨8,16,16,24⟩) else (⟨0,0,0,0⟩,⟨8,-16,-16,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,8,-8,24⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,16,32,-24⟩) else (⟨0,0,0,0⟩,⟨-24,16,32,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-24,16,0,24⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩))) (if checker then (if rev then (⟨-16,8,-24,16⟩,⟨16,-24,-24,-32⟩) else (⟨16,8,-24,-16⟩,⟨16,24,24,-32⟩)) else (if rev then (⟨-8,-24,-24,-8⟩,⟨16,24,24,0⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩)))
    (by decide +kernel) (by decide +kernel) (s14_0_m3_m5 checker rev) (s14_2_m3_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s15_1_m3_m3 (checker rev : Bool) :
    value (table checker rev) 15 ⟨1,-3,-3⟩ = (if checker then (if rev then (⟨8,16,-16,-40⟩,⟨40,16,0,-72⟩) else (⟨8,-16,16,-40⟩,⟨-40,16,0,72⟩)) else (if rev then (⟨-24,8,24,-40⟩,⟨-40,16,32,72⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩))) := by
  exact atNamed (table checker rev) 14 ⟨1,-3,-3⟩ ⟨0,-3,-3⟩ ⟨2,-3,-3⟩
    (if checker then (if rev then (⟨-8,0,0,-24⟩,⟨16,-16,-16,16⟩) else (⟨-8,0,0,-24⟩,⟨-16,-16,-16,-16⟩)) else (if rev then (⟨-8,-8,8,8⟩,⟨16,16,-48,-16⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩))) (if checker then (if rev then (⟨-8,0,-16,8⟩,⟨-16,48,80,16⟩) else (⟨8,0,-16,-8⟩,⟨-16,-48,-80,16⟩)) else (if rev then (⟨8,0,16,-8⟩,⟨-16,-48,-80,16⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩))) (if checker then (if rev then (⟨8,16,-16,-40⟩,⟨40,16,0,-72⟩) else (⟨8,-16,16,-40⟩,⟨-40,16,0,72⟩)) else (if rev then (⟨-24,8,24,-40⟩,⟨-40,16,32,72⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩)))
    (by decide +kernel) (by decide +kernel) (s14_0_m3_m3 checker rev) (s14_2_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_m1_m6_m5 (checker rev : Bool) :
    value (table checker rev) 16 ⟨-1,-6,-5⟩ = (if checker then (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))) := by
  exact atNamed (table checker rev) 15 ⟨-1,-6,-5⟩ ⟨-1,-7,-5⟩ ⟨-1,-5,-5⟩
    zeroJ (if checker then (⟨0,-8,-8,0⟩,⟨16,0,0,-16⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩))) (if checker then (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 15 ⟨-1,-7,-5⟩ (by decide +kernel)) (s15_m1_m5_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_m1_m6_m3 (checker rev : Bool) :
    value (table checker rev) 16 ⟨-1,-6,-3⟩ = (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))) := by
  exact atNamed (table checker rev) 15 ⟨-1,-6,-3⟩ ⟨-1,-7,-3⟩ ⟨-1,-5,-3⟩
    zeroJ (if checker then (⟨-8,0,0,8⟩,⟨0,-16,-16,0⟩) else (if rev then (⟨-8,0,0,8⟩,⟨8,0,0,-8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 15 ⟨-1,-7,-3⟩ (by decide +kernel)) (s15_m1_m5_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_m1_m4_m5 (checker rev : Bool) :
    value (table checker rev) 16 ⟨-1,-4,-5⟩ = (if checker then (⟨0,8,8,0⟩,⟨-16,0,0,-32⟩) else (if rev then (⟨-8,-8,-8,8⟩,⟨16,-24,-8,-32⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩))) := by
  exact atNamed (table checker rev) 15 ⟨-1,-4,-5⟩ ⟨-1,-5,-5⟩ ⟨-1,-3,-5⟩
    (if checker then (⟨0,-8,-8,0⟩,⟨16,0,0,-16⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩))) (if checker then (if rev then (⟨-8,16,16,-8⟩,⟨16,-8,24,-16⟩) else (⟨-8,-16,-16,-8⟩,⟨-16,-8,24,16⟩)) else (if rev then (⟨-8,-16,-16,-8⟩,⟨8,24,24,8⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩))) (if checker then (⟨0,8,8,0⟩,⟨-16,0,0,-32⟩) else (if rev then (⟨-8,-8,-8,8⟩,⟨16,-24,-8,-32⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩)))
    (by decide +kernel) (by decide +kernel) (s15_m1_m5_m5 checker rev) (s15_m1_m3_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_m1_m4_m3 (checker rev : Bool) :
    value (table checker rev) 16 ⟨-1,-4,-3⟩ = (if checker then (if rev then (⟨8,0,0,-8⟩,⟨-32,16,0,-32⟩) else (⟨8,0,0,-8⟩,⟨32,16,0,32⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-72,-16,64,24⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩))) := by
  exact atNamed (table checker rev) 15 ⟨-1,-4,-3⟩ ⟨-1,-5,-3⟩ ⟨-1,-3,-3⟩
    (if checker then (⟨-8,0,0,8⟩,⟨0,-16,-16,0⟩) else (if rev then (⟨-8,0,0,8⟩,⟨8,0,0,-8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) (if checker then (if rev then (⟨-16,-8,8,-16⟩,⟨-24,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨-24,16,-16,-8⟩)) else (if rev then (⟨-48,-8,8,16⟩,⟨8,-24,-8,56⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩))) (if checker then (if rev then (⟨8,0,0,-8⟩,⟨-32,16,0,-32⟩) else (⟨8,0,0,-8⟩,⟨32,16,0,32⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-72,-16,64,24⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩)))
    (by decide +kernel) (by decide +kernel) (s15_m1_m5_m3 checker rev) (s15_m1_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_1_m6_m5 (checker rev : Bool) :
    value (table checker rev) 16 ⟨1,-6,-5⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,24,24,0⟩) else (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩))) := by
  exact atNamed (table checker rev) 15 ⟨1,-6,-5⟩ ⟨1,-7,-5⟩ ⟨1,-5,-5⟩
    zeroJ (if checker then (⟨-16,0,0,16⟩,⟨0,-8,-8,0⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,24,24,0⟩) else (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 15 ⟨1,-7,-5⟩ (by decide +kernel)) (s15_1_m5_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_1_m6_m3 (checker rev : Bool) :
    value (table checker rev) 16 ⟨1,-6,-3⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (⟨0,0,0,0⟩,⟨24,0,0,-24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩))) := by
  exact atNamed (table checker rev) 15 ⟨1,-6,-3⟩ ⟨1,-7,-3⟩ ⟨1,-5,-3⟩
    zeroJ (if checker then (⟨0,-16,-16,0⟩,⟨8,0,0,-8⟩) else (if rev then (⟨8,0,0,-8⟩,⟨-8,0,0,8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (⟨0,0,0,0⟩,⟨24,0,0,-24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 15 ⟨1,-7,-3⟩ (by decide +kernel)) (s15_1_m5_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_1_m4_m5 (checker rev : Bool) :
    value (table checker rev) 16 ⟨1,-4,-5⟩ = (if checker then (if rev then (⟨-8,0,0,8⟩,⟨8,-40,-40,-56⟩) else (⟨-8,0,0,8⟩,⟨-8,-40,-40,56⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨40,16,32,-24⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩))) := by
  exact atNamed (table checker rev) 15 ⟨1,-4,-5⟩ ⟨1,-5,-5⟩ ⟨1,-3,-5⟩
    (if checker then (⟨-16,0,0,16⟩,⟨0,-8,-8,0⟩) else (if rev then (⟨0,-8,-8,0⟩,⟨0,8,8,0⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩))) (if checker then (if rev then (⟨-16,8,-24,16⟩,⟨16,-24,-24,-32⟩) else (⟨16,8,-24,-16⟩,⟨16,24,24,-32⟩)) else (if rev then (⟨-8,-24,-24,-8⟩,⟨16,24,24,0⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩))) (if checker then (if rev then (⟨-8,0,0,8⟩,⟨8,-40,-40,-56⟩) else (⟨-8,0,0,8⟩,⟨-8,-40,-40,56⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨40,16,32,-24⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩)))
    (by decide +kernel) (by decide +kernel) (s15_1_m5_m5 checker rev) (s15_1_m3_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s16_1_m4_m3 (checker rev : Bool) :
    value (table checker rev) 16 ⟨1,-4,-3⟩ = (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨24,24,40,-88⟩) else (⟨0,-8,-8,0⟩,⟨24,-24,-40,-88⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-48,-8,72,96⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩))) := by
  exact atNamed (table checker rev) 15 ⟨1,-4,-3⟩ ⟨1,-5,-3⟩ ⟨1,-3,-3⟩
    (if checker then (⟨0,-16,-16,0⟩,⟨8,0,0,-8⟩) else (if rev then (⟨8,0,0,-8⟩,⟨-8,0,0,8⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))) (if checker then (if rev then (⟨8,16,-16,-40⟩,⟨40,16,0,-72⟩) else (⟨8,-16,16,-40⟩,⟨-40,16,0,72⟩)) else (if rev then (⟨-24,8,24,-40⟩,⟨-40,16,32,72⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩))) (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨24,24,40,-88⟩) else (⟨0,-8,-8,0⟩,⟨24,-24,-40,-88⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-48,-8,72,96⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩)))
    (by decide +kernel) (by decide +kernel) (s15_1_m5_m3 checker rev) (s15_1_m3_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_m1_m6_m6 (checker rev : Bool) :
    value (table checker rev) 17 ⟨-1,-6,-6⟩ = (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))) := by
  exact atNamed (table checker rev) 16 ⟨-1,-6,-6⟩ ⟨-1,-6,-7⟩ ⟨-1,-6,-5⟩
    zeroJ (if checker then (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))) (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 16 ⟨-1,-6,-7⟩ (by decide +kernel)) (s16_m1_m6_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_m1_m6_m4 (checker rev : Bool) :
    value (table checker rev) 17 ⟨-1,-6,-4⟩ = (if checker then (⟨24,0,0,-24⟩,⟨0,24,24,0⟩) else (if rev then (⟨8,8,8,-8⟩,⟨-8,8,8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩))) := by
  exact atNamed (table checker rev) 16 ⟨-1,-6,-4⟩ ⟨-1,-6,-5⟩ ⟨-1,-6,-3⟩
    (if checker then (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))) (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))) (if checker then (⟨24,0,0,-24⟩,⟨0,24,24,0⟩) else (if rev then (⟨8,8,8,-8⟩,⟨-8,8,8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s16_m1_m6_m5 checker rev) (s16_m1_m6_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_m1_m4_m6 (checker rev : Bool) :
    value (table checker rev) 17 ⟨-1,-4,-6⟩ = (if checker then (⟨0,0,0,0⟩,⟨0,24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-32,-24,-40,16⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩))) := by
  exact atNamed (table checker rev) 16 ⟨-1,-4,-6⟩ ⟨-1,-4,-7⟩ ⟨-1,-4,-5⟩
    zeroJ (if checker then (⟨0,8,8,0⟩,⟨-16,0,0,-32⟩) else (if rev then (⟨-8,-8,-8,8⟩,⟨16,-24,-8,-32⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩))) (if checker then (⟨0,0,0,0⟩,⟨0,24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-32,-24,-40,16⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 16 ⟨-1,-4,-7⟩ (by decide +kernel)) (s16_m1_m4_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_m1_m4_m4 (checker rev : Bool) :
    value (table checker rev) 17 ⟨-1,-4,-4⟩ = (if checker then (if rev then (⟨0,-8,40,0⟩,⟨24,32,-32,-8⟩) else (⟨0,-8,40,0⟩,⟨24,-32,32,-8⟩)) else (if rev then (⟨16,8,24,0⟩,⟨-24,80,32,-56⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩))) := by
  exact atNamed (table checker rev) 16 ⟨-1,-4,-4⟩ ⟨-1,-4,-5⟩ ⟨-1,-4,-3⟩
    (if checker then (⟨0,8,8,0⟩,⟨-16,0,0,-32⟩) else (if rev then (⟨-8,-8,-8,8⟩,⟨16,-24,-8,-32⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩))) (if checker then (if rev then (⟨8,0,0,-8⟩,⟨-32,16,0,-32⟩) else (⟨8,0,0,-8⟩,⟨32,16,0,32⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨-72,-16,64,24⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩))) (if checker then (if rev then (⟨0,-8,40,0⟩,⟨24,32,-32,-8⟩) else (⟨0,-8,40,0⟩,⟨24,-32,32,-8⟩)) else (if rev then (⟨16,8,24,0⟩,⟨-24,80,32,-56⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩)))
    (by decide +kernel) (by decide +kernel) (s16_m1_m4_m5 checker rev) (s16_m1_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_1_m6_m6 (checker rev : Bool) :
    value (table checker rev) 17 ⟨1,-6,-6⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,0,0,-24⟩) else (⟨0,0,0,0⟩,⟨-24,0,0,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))) := by
  exact atNamed (table checker rev) 16 ⟨1,-6,-6⟩ ⟨1,-6,-7⟩ ⟨1,-6,-5⟩
    zeroJ (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,24,24,0⟩) else (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,0,0,-24⟩) else (⟨0,0,0,0⟩,⟨-24,0,0,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 16 ⟨1,-6,-7⟩ (by decide +kernel)) (s16_1_m6_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_1_m6_m4 (checker rev : Bool) :
    value (table checker rev) 17 ⟨1,-6,-4⟩ = (if checker then (if rev then (⟨-24,0,0,24⟩,⟨0,24,24,0⟩) else (⟨24,0,0,-24⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨8,8,8,-8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩))) := by
  exact atNamed (table checker rev) 16 ⟨1,-6,-4⟩ ⟨1,-6,-5⟩ ⟨1,-6,-3⟩
    (if checker then (if rev then (⟨0,0,0,0⟩,⟨0,24,24,0⟩) else (⟨0,0,0,0⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (⟨0,0,0,0⟩,⟨24,0,0,-24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩))) (if checker then (if rev then (⟨-24,0,0,24⟩,⟨0,24,24,0⟩) else (⟨24,0,0,-24⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨8,8,8,-8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (s16_1_m6_m5 checker rev) (s16_1_m6_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_1_m4_m6 (checker rev : Bool) :
    value (table checker rev) 17 ⟨1,-4,-6⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,-8,-56,48⟩) else (⟨0,0,0,0⟩,⟨-48,8,56,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-48,-32,-24⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩))) := by
  exact atNamed (table checker rev) 16 ⟨1,-4,-6⟩ ⟨1,-4,-7⟩ ⟨1,-4,-5⟩
    zeroJ (if checker then (if rev then (⟨-8,0,0,8⟩,⟨8,-40,-40,-56⟩) else (⟨-8,0,0,8⟩,⟨-8,-40,-40,56⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨40,16,32,-24⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,-8,-56,48⟩) else (⟨0,0,0,0⟩,⟨-48,8,56,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-48,-32,-24⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩)))
    (by decide +kernel) (by decide +kernel) (outside (table checker rev) 16 ⟨1,-4,-7⟩ (by decide +kernel)) (s16_1_m4_m5 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s17_1_m4_m4 (checker rev : Bool) :
    value (table checker rev) 17 ⟨1,-4,-4⟩ = (if checker then (if rev then (⟨32,8,56,-32⟩,⟨24,-32,-96,-40⟩) else (⟨32,-8,-56,-32⟩,⟨-24,-32,-96,40⟩)) else (if rev then (⟨-24,32,16,40⟩,⟨0,40,88,-80⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩))) := by
  exact atNamed (table checker rev) 16 ⟨1,-4,-4⟩ ⟨1,-4,-5⟩ ⟨1,-4,-3⟩
    (if checker then (if rev then (⟨-8,0,0,8⟩,⟨8,-40,-40,-56⟩) else (⟨-8,0,0,8⟩,⟨-8,-40,-40,56⟩)) else (if rev then (⟨-8,-8,-8,8⟩,⟨40,16,32,-24⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩))) (if checker then (if rev then (⟨0,-8,-8,0⟩,⟨24,24,40,-88⟩) else (⟨0,-8,-8,0⟩,⟨24,-24,-40,-88⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-48,-8,72,96⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩))) (if checker then (if rev then (⟨32,8,56,-32⟩,⟨24,-32,-96,-40⟩) else (⟨32,-8,-56,-32⟩,⟨-24,-32,-96,40⟩)) else (if rev then (⟨-24,32,16,40⟩,⟨0,40,88,-80⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩)))
    (by decide +kernel) (by decide +kernel) (s16_1_m4_m5 checker rev) (s16_1_m4_m3 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s18_0_m6_m6 (checker rev : Bool) :
    value (table checker rev) 18 ⟨0,-6,-6⟩ = (if checker then (if rev then (⟨0,-24,-24,0⟩,⟨0,-24,-24,0⟩) else (⟨0,-24,-24,0⟩,⟨0,24,24,0⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-8,-8,-8,8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩))) := by
  exact atNamed (table checker rev) 17 ⟨0,-6,-6⟩ ⟨-1,-6,-6⟩ ⟨1,-6,-6⟩
    (if checker then (⟨0,0,0,0⟩,⟨-24,0,0,24⟩) else (if rev then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨24,0,0,-24⟩) else (⟨0,0,0,0⟩,⟨-24,0,0,24⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))) (if checker then (if rev then (⟨0,-24,-24,0⟩,⟨0,-24,-24,0⟩) else (⟨0,-24,-24,0⟩,⟨0,24,24,0⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-8,-8,-8,8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩)))
    (by decide +kernel) (by decide +kernel) (s17_m1_m6_m6 checker rev) (s17_1_m6_m6 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s18_0_m6_m4 (checker rev : Bool) :
    value (table checker rev) 18 ⟨0,-6,-4⟩ = zeroJ := by
  exact atNamed (table checker rev) 17 ⟨0,-6,-4⟩ ⟨-1,-6,-4⟩ ⟨1,-6,-4⟩
    (if checker then (⟨24,0,0,-24⟩,⟨0,24,24,0⟩) else (if rev then (⟨8,8,8,-8⟩,⟨-8,8,8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩))) (if checker then (if rev then (⟨-24,0,0,24⟩,⟨0,24,24,0⟩) else (⟨24,0,0,-24⟩,⟨0,-24,-24,0⟩)) else (if rev then (⟨-8,8,8,8⟩,⟨8,8,8,-8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩))) zeroJ
    (by decide +kernel) (by decide +kernel) (s17_m1_m6_m4 checker rev) (s17_1_m6_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s18_0_m4_m6 (checker rev : Bool) :
    value (table checker rev) 18 ⟨0,-4,-6⟩ = (if checker then (if rev then (⟨-24,0,0,-24⟩,⟨-8,48,48,56⟩) else (⟨-24,0,0,-24⟩,⟨8,48,48,-56⟩)) else (if rev then (⟨24,-32,-16,-40⟩,⟨-48,-8,-24,32⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩))) := by
  exact atNamed (table checker rev) 17 ⟨0,-4,-6⟩ ⟨-1,-4,-6⟩ ⟨1,-4,-6⟩
    (if checker then (⟨0,0,0,0⟩,⟨0,24,-24,0⟩) else (if rev then (⟨0,0,0,0⟩,⟨-32,-24,-40,16⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,-8,-56,48⟩) else (⟨0,0,0,0⟩,⟨-48,8,56,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨8,-48,-32,-24⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩))) (if checker then (if rev then (⟨-24,0,0,-24⟩,⟨-8,48,48,56⟩) else (⟨-24,0,0,-24⟩,⟨8,48,48,-56⟩)) else (if rev then (⟨24,-32,-16,-40⟩,⟨-48,-8,-24,32⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩)))
    (by decide +kernel) (by decide +kernel) (s17_m1_m4_m6 checker rev) (s17_1_m4_m6 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s18_0_m4_m4 (checker rev : Bool) :
    value (table checker rev) 18 ⟨0,-4,-4⟩ = (if checker then (if rev then (⟨-32,16,48,-32⟩,⟨0,-16,16,64⟩) else (⟨32,16,48,32⟩,⟨0,16,-16,64⟩)) else (if rev then (⟨-64,-16,80,32⟩,⟨16,32,-64,-48⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩))) := by
  exact atNamed (table checker rev) 17 ⟨0,-4,-4⟩ ⟨-1,-4,-4⟩ ⟨1,-4,-4⟩
    (if checker then (if rev then (⟨0,-8,40,0⟩,⟨24,32,-32,-8⟩) else (⟨0,-8,40,0⟩,⟨24,-32,32,-8⟩)) else (if rev then (⟨16,8,24,0⟩,⟨-24,80,32,-56⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩))) (if checker then (if rev then (⟨32,8,56,-32⟩,⟨24,-32,-96,-40⟩) else (⟨32,-8,-56,-32⟩,⟨-24,-32,-96,40⟩)) else (if rev then (⟨-24,32,16,40⟩,⟨0,40,88,-80⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩))) (if checker then (if rev then (⟨-32,16,48,-32⟩,⟨0,-16,16,64⟩) else (⟨32,16,48,32⟩,⟨0,16,-16,64⟩)) else (if rev then (⟨-64,-16,80,32⟩,⟨16,32,-64,-48⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩)))
    (by decide +kernel) (by decide +kernel) (s17_m1_m4_m4 checker rev) (s17_1_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s19_0_m5_m6 (checker rev : Bool) :
    value (table checker rev) 19 ⟨0,-5,-6⟩ = (if checker then (if rev then (⟨24,-24,-24,-24⟩,⟨24,8,56,-72⟩) else (⟨-24,-24,-24,24⟩,⟨24,-8,-56,-72⟩)) else (if rev then (⟨16,-16,-16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩))) := by
  exact atNamed (table checker rev) 18 ⟨0,-5,-6⟩ ⟨0,-6,-6⟩ ⟨0,-4,-6⟩
    (if checker then (if rev then (⟨0,-24,-24,0⟩,⟨0,-24,-24,0⟩) else (⟨0,-24,-24,0⟩,⟨0,24,24,0⟩)) else (if rev then (⟨8,-8,-8,-8⟩,⟨-8,-8,-8,8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩))) (if checker then (if rev then (⟨-24,0,0,-24⟩,⟨-8,48,48,56⟩) else (⟨-24,0,0,-24⟩,⟨8,48,48,-56⟩)) else (if rev then (⟨24,-32,-16,-40⟩,⟨-48,-8,-24,32⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩))) (if checker then (if rev then (⟨24,-24,-24,-24⟩,⟨24,8,56,-72⟩) else (⟨-24,-24,-24,24⟩,⟨24,-8,-56,-72⟩)) else (if rev then (⟨16,-16,-16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩)))
    (by decide +kernel) (by decide +kernel) (s18_0_m6_m6 checker rev) (s18_0_m4_m6 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s19_0_m5_m4 (checker rev : Bool) :
    value (table checker rev) 19 ⟨0,-5,-4⟩ = (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,16,112,-48⟩) else (⟨0,0,0,0⟩,⟨48,16,112,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,-32,32,96⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩))) := by
  exact atNamed (table checker rev) 18 ⟨0,-5,-4⟩ ⟨0,-6,-4⟩ ⟨0,-4,-4⟩
    zeroJ (if checker then (if rev then (⟨-32,16,48,-32⟩,⟨0,-16,16,64⟩) else (⟨32,16,48,32⟩,⟨0,16,-16,64⟩)) else (if rev then (⟨-64,-16,80,32⟩,⟨16,32,-64,-48⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,16,112,-48⟩) else (⟨0,0,0,0⟩,⟨48,16,112,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,-32,32,96⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩)))
    (by decide +kernel) (by decide +kernel) (s18_0_m6_m4 checker rev) (s18_0_m4_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem s20_0_m5_m5 (checker rev : Bool) :
    value (table checker rev) 20 ⟨0,-5,-5⟩ = (if checker then (if rev then (⟨16,0,48,32⟩,⟨16,48,-48,-112⟩) else (⟨-16,0,48,-32⟩,⟨16,-48,48,-112⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,32,96,-32⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩))) := by
  exact atNamed (table checker rev) 19 ⟨0,-5,-5⟩ ⟨0,-5,-6⟩ ⟨0,-5,-4⟩
    (if checker then (if rev then (⟨24,-24,-24,-24⟩,⟨24,8,56,-72⟩) else (⟨-24,-24,-24,24⟩,⟨24,-8,-56,-72⟩)) else (if rev then (⟨16,-16,-16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩))) (if checker then (if rev then (⟨0,0,0,0⟩,⟨-48,16,112,-48⟩) else (⟨0,0,0,0⟩,⟨48,16,112,48⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,-32,32,96⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩))) (if checker then (if rev then (⟨16,0,48,32⟩,⟨16,48,-48,-112⟩) else (⟨-16,0,48,-32⟩,⟨16,-48,48,-112⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,32,96,-32⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩)))
    (by decide +kernel) (by decide +kernel) (s19_0_m5_m6 checker rev) (s19_0_m5_m4 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

/-- The four signed cases at the exact existing unfiltered twenty-tick probe. -/
theorem nativeTwenty (checker rev : Bool) :
    value (table checker rev) 20 Trial142.probe = (if checker then (if rev then (⟨16,0,48,32⟩,⟨16,48,-48,-112⟩) else (⟨-16,0,48,-32⟩,⟨16,-48,48,-112⟩)) else (if rev then (⟨0,0,0,0⟩,⟨-32,32,96,-32⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩))) :=
  s20_0_m5_m5 checker rev

theorem twentyGuard (checker rev : Bool) :
    openFirstAt Trial142.probe true (Native142.state 20 (table checker rev)) ↔ checker = true := by
  rw [Native142.openIff,nativeTwenty]
  cases checker <;> cases rev <;> simp [firstOpen]

open APFOne APFPaper1.Continuation

/-- Separate four-key experiment on the two supplied geometries. This is the
existing native direct make/reread, with the whole task and future bill. -/
theorem filter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b checker rev : Bool) (k : Fin 2) :
    let L := table checker rev
    let x := Trial143.launch L b
    let y := Trial142.output L k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x (Trial143.serviceEnd L k) ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    (∀ z, Executes stepQO (Trial142.full k) x z ↔ checker = true ∧ z = y) ∧
    OccupiedFlight.charge (Trial142.full k) = insert Trial142.address Dispatch.keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (Trial142.full k) = 4*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,Trial142.full k⟩ ↔ checker = true ∧ 4 ≤ cap C gTwo) ∧
    (checker = true → Return.satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 Trial142.entry = true ∧
      ∀ {h : APFOne.Ctx} (u : Word APFOne.Fr gTwo h), InClassQO C gTwo x ⟨h,(Trial142.full k).append u⟩ ↔
       (∃ z, Executes stepQO u y z) ∧
        calibration gTwo (insert Trial142.address Dispatch.keys ∪ OccupiedFlight.charge u) ≤ cap C gTwo) := by
  intro L x y
  simpa only [twentyGuard,L,x,y,Trial143.launch,Trial143.serviceEnd] using
    Trial142.named C hc hr b k (table checker rev)

end Seeker.Flight144
