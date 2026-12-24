/-
name: APFSeeker_On_the_two_nominated_tables_of_links_the_field_at_tick_eighteen_is_one_of_two_bright_pairs_at_one_of_two_ports_and_nothing_at_the_other
title: On the two nominated tables of links the field at tick eighteen is one of two bright pairs at one of two ports, and nothing at the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 pattern: the port that is bright names the table. It is worked out cell by cell from the original seed.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoPortsAtTickEighteenAndWhatIsBrightThere

set_option autoImplicit false

namespace Ports364

open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open Seeker.Native142 (value atNamed outside)

open Seeker.Link226 (table)

private theorem cell_0_0_0_0 (s : Bool) :
    value (table s) 0 ⟨0,0,0⟩ = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by
  rfl

private theorem cell_1_0_1_0 (s : Bool) :
    value (table s) 1 ⟨0,1,0⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 0 ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩
    (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_0_0_0_0 s) (outside (table s) 0 ⟨0,2,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_2_0_1_1 (s : Bool) :
    value (table s) 2 ⟨0,1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 1 ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_1_0_1_0 s) (outside (table s) 1 ⟨0,1,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_3_m1_1_1 (s : Bool) :
    value (table s) 3 ⟨-1,1,1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (table s) 2 ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 2 ⟨-2,1,1⟩ (by decide +kernel)) (cell_2_0_1_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_4_m1_2_1 (s : Bool) :
    value (table s) 4 ⟨-1,2,1⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 3 ⟨-1,2,1⟩ ⟨-1,1,1⟩ ⟨-1,3,1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_3_m1_1_1 s) (outside (table s) 3 ⟨-1,3,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_5_m1_2_2 (s : Bool) :
    value (table s) 5 ⟨-1,2,2⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 4 ⟨-1,2,2⟩ ⟨-1,2,1⟩ ⟨-1,2,3⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_4_m1_2_1 s) (outside (table s) 4 ⟨-1,2,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_6_m2_2_2 (s : Bool) :
    value (table s) 6 ⟨-2,2,2⟩ = (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) := by
  exact atNamed (table s) 5 ⟨-2,2,2⟩ ⟨-3,2,2⟩ ⟨-1,2,2⟩
    zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 5 ⟨-3,2,2⟩ (by decide +kernel)) (cell_5_m1_2_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_7_m2_3_2 (s : Bool) :
    value (table s) 7 ⟨-2,3,2⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 6 ⟨-2,3,2⟩ ⟨-2,2,2⟩ ⟨-2,4,2⟩
    (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_6_m2_2_2 s) (outside (table s) 6 ⟨-2,4,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_m2_3_3 (s : Bool) :
    value (table s) 8 ⟨-2,3,3⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 7 ⟨-2,3,3⟩ ⟨-2,3,2⟩ ⟨-2,3,4⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_7_m2_3_2 s) (outside (table s) 7 ⟨-2,3,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_9_m3_3_3 (s : Bool) :
    value (table s) 9 ⟨-3,3,3⟩ = (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) := by
  exact atNamed (table s) 8 ⟨-3,3,3⟩ ⟨-4,3,3⟩ ⟨-2,3,3⟩
    zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 8 ⟨-4,3,3⟩ (by decide +kernel)) (cell_8_m2_3_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_m3_4_3 (s : Bool) :
    value (table s) 10 ⟨-3,4,3⟩ = (⟨4,0,0,4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 9 ⟨-3,4,3⟩ ⟨-3,3,3⟩ ⟨-3,5,3⟩
    (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) zeroJ (⟨4,0,0,4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_9_m3_3_3 s) (outside (table s) 9 ⟨-3,5,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_m3_4_4 (s : Bool) :
    value (table s) 11 ⟨-3,4,4⟩ = (⟨4,0,0,4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 10 ⟨-3,4,4⟩ ⟨-3,4,3⟩ ⟨-3,4,5⟩
    (⟨4,0,0,4⟩,⟨0,0,0,0⟩) zeroJ (⟨4,0,0,4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_10_m3_4_3 s) (outside (table s) 10 ⟨-3,4,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_3_1_1_1 (s : Bool) :
    value (table s) 3 ⟨1,1,1⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 2 ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_2_0_1_1 s) (outside (table s) 2 ⟨2,1,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_4_1_2_1 (s : Bool) :
    value (table s) 4 ⟨1,2,1⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 3 ⟨1,2,1⟩ ⟨1,1,1⟩ ⟨1,3,1⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_3_1_1_1 s) (outside (table s) 3 ⟨1,3,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_5_1_2_2 (s : Bool) :
    value (table s) 5 ⟨1,2,2⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 4 ⟨1,2,2⟩ ⟨1,2,1⟩ ⟨1,2,3⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_4_1_2_1 s) (outside (table s) 4 ⟨1,2,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_6_0_2_2 (s : Bool) :
    value (table s) 6 ⟨0,2,2⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)) := by
  exact atNamed (table s) 5 ⟨0,2,2⟩ ⟨-1,2,2⟩ ⟨1,2,2⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (cell_5_m1_2_2 s) (cell_5_1_2_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_7_0_3_2 (s : Bool) :
    value (table s) 7 ⟨0,3,2⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 6 ⟨0,3,2⟩ ⟨0,2,2⟩ ⟨0,4,2⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_6_0_2_2 s) (outside (table s) 6 ⟨0,4,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_0_3_3 (s : Bool) :
    value (table s) 8 ⟨0,3,3⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 7 ⟨0,3,3⟩ ⟨0,3,2⟩ ⟨0,3,4⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_7_0_3_2 s) (outside (table s) 7 ⟨0,3,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_9_m1_3_3 (s : Bool) :
    value (table s) 9 ⟨-1,3,3⟩ = (if s then (⟨0,-4,4,0⟩,⟨4,-4,4,4⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩)) := by
  exact atNamed (table s) 8 ⟨-1,3,3⟩ ⟨-2,3,3⟩ ⟨0,3,3⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) (if s then (⟨0,-4,4,0⟩,⟨4,-4,4,4⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_8_m2_3_3 s) (cell_8_0_3_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_m1_4_3 (s : Bool) :
    value (table s) 10 ⟨-1,4,3⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 9 ⟨-1,4,3⟩ ⟨-1,3,3⟩ ⟨-1,5,3⟩
    (if s then (⟨0,-4,4,0⟩,⟨4,-4,4,4⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_9_m1_3_3 s) (outside (table s) 9 ⟨-1,5,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_m1_4_4 (s : Bool) :
    value (table s) 11 ⟨-1,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 10 ⟨-1,4,4⟩ ⟨-1,4,3⟩ ⟨-1,4,5⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_m1_4_3 s) (outside (table s) 10 ⟨-1,4,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_12_m2_4_4 (s : Bool) :
    value (table s) 12 ⟨-2,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,4⟩,⟨8,-4,4,8⟩)) := by
  exact atNamed (table s) 11 ⟨-2,4,4⟩ ⟨-3,4,4⟩ ⟨-1,4,4⟩
    (⟨4,0,0,4⟩,⟨0,0,0,0⟩) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,4⟩,⟨8,-4,4,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_m3_4_4 s) (cell_11_m1_4_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_m2_5_4 (s : Bool) :
    value (table s) 13 ⟨-2,5,4⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨-2,5,4⟩ ⟨-2,4,4⟩ ⟨-2,6,4⟩
    (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,0,0,4⟩,⟨8,-4,4,8⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_m2_4_4 s) (outside (table s) 12 ⟨-2,6,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_m2_5_5 (s : Bool) :
    value (table s) 14 ⟨-2,5,5⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 13 ⟨-2,5,5⟩ ⟨-2,5,4⟩ ⟨-2,5,6⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_m2_5_4 s) (outside (table s) 13 ⟨-2,5,6⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_6_2_2_2 (s : Bool) :
    value (table s) 6 ⟨2,2,2⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 5 ⟨2,2,2⟩ ⟨1,2,2⟩ ⟨3,2,2⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_5_1_2_2 s) (outside (table s) 5 ⟨3,2,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_7_2_3_2 (s : Bool) :
    value (table s) 7 ⟨2,3,2⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 6 ⟨2,3,2⟩ ⟨2,2,2⟩ ⟨2,4,2⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_6_2_2_2 s) (outside (table s) 6 ⟨2,4,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_2_3_3 (s : Bool) :
    value (table s) 8 ⟨2,3,3⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 7 ⟨2,3,3⟩ ⟨2,3,2⟩ ⟨2,3,4⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_7_2_3_2 s) (outside (table s) 7 ⟨2,3,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_9_1_3_3 (s : Bool) :
    value (table s) 9 ⟨1,3,3⟩ = (if s then (⟨4,-4,4,4⟩,⟨4,0,0,4⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩)) := by
  exact atNamed (table s) 8 ⟨1,3,3⟩ ⟨0,3,3⟩ ⟨2,3,3⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,-4,4,4⟩,⟨4,0,0,4⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_8_0_3_3 s) (cell_8_2_3_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_1_4_3 (s : Bool) :
    value (table s) 10 ⟨1,4,3⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 9 ⟨1,4,3⟩ ⟨1,3,3⟩ ⟨1,5,3⟩
    (if s then (⟨4,-4,4,4⟩,⟨4,0,0,4⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_9_1_3_3 s) (outside (table s) 9 ⟨1,5,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_1_4_4 (s : Bool) :
    value (table s) 11 ⟨1,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 10 ⟨1,4,4⟩ ⟨1,4,3⟩ ⟨1,4,5⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_1_4_3 s) (outside (table s) 10 ⟨1,4,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_12_0_4_4 (s : Bool) :
    value (table s) 12 ⟨0,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨8,-4,4,8⟩,⟨4,-8,8,4⟩)) := by
  exact atNamed (table s) 11 ⟨0,4,4⟩ ⟨-1,4,4⟩ ⟨1,4,4⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨8,-4,4,8⟩,⟨4,-8,8,4⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_m1_4_4 s) (cell_11_1_4_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_0_5_4 (s : Bool) :
    value (table s) 13 ⟨0,5,4⟩ = (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨0,5,4⟩ ⟨0,4,4⟩ ⟨0,6,4⟩
    (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨8,-4,4,8⟩,⟨4,-8,8,4⟩)) zeroJ (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_0_4_4 s) (outside (table s) 12 ⟨0,6,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_0_5_5 (s : Bool) :
    value (table s) 14 ⟨0,5,5⟩ = (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 13 ⟨0,5,5⟩ ⟨0,5,4⟩ ⟨0,5,6⟩
    (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_0_5_4 s) (outside (table s) 13 ⟨0,5,6⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_15_m1_5_5 (s : Bool) :
    value (table s) 15 ⟨-1,5,5⟩ = (if s then (⟨4,-4,4,4⟩,⟨4,4,-4,4⟩) else (⟨8,-8,8,8⟩,⟨16,0,0,16⟩)) := by
  exact atNamed (table s) 14 ⟨-1,5,5⟩ ⟨-2,5,5⟩ ⟨0,5,5⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) (if s then (⟨4,-4,4,4⟩,⟨4,4,-4,4⟩) else (⟨8,-8,8,8⟩,⟨16,0,0,16⟩))
    (by decide +kernel) (by decide +kernel) (cell_14_m2_5_5 s) (cell_14_0_5_5 s)
    (by cases s <;> decide +kernel)

private theorem cell_16_m1_6_5 (s : Bool) :
    value (table s) 16 ⟨-1,6,5⟩ = (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 15 ⟨-1,6,5⟩ ⟨-1,5,5⟩ ⟨-1,7,5⟩
    (if s then (⟨4,-4,4,4⟩,⟨4,4,-4,4⟩) else (⟨8,-8,8,8⟩,⟨16,0,0,16⟩)) zeroJ (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_15_m1_5_5 s) (outside (table s) 15 ⟨-1,7,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_17_m1_6_6 (s : Bool) :
    value (table s) 17 ⟨-1,6,6⟩ = (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 16 ⟨-1,6,6⟩ ⟨-1,6,5⟩ ⟨-1,6,7⟩
    (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_16_m1_6_5 s) (outside (table s) 16 ⟨-1,6,7⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_9_3_3_3 (s : Bool) :
    value (table s) 9 ⟨3,3,3⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 8 ⟨3,3,3⟩ ⟨2,3,3⟩ ⟨4,3,3⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_8_2_3_3 s) (outside (table s) 8 ⟨4,3,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_10_3_4_3 (s : Bool) :
    value (table s) 10 ⟨3,4,3⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 9 ⟨3,4,3⟩ ⟨3,3,3⟩ ⟨3,5,3⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_9_3_3_3 s) (outside (table s) 9 ⟨3,5,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_3_4_4 (s : Bool) :
    value (table s) 11 ⟨3,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 10 ⟨3,4,4⟩ ⟨3,4,3⟩ ⟨3,4,5⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_3_4_3 s) (outside (table s) 10 ⟨3,4,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_12_2_4_4 (s : Bool) :
    value (table s) 12 ⟨2,4,4⟩ = (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,-8,8,4⟩,⟨0,-4,4,0⟩)) := by
  exact atNamed (table s) 11 ⟨2,4,4⟩ ⟨1,4,4⟩ ⟨3,4,4⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,-8,8,4⟩,⟨0,-4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_1_4_4 s) (cell_11_3_4_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_2_5_4 (s : Bool) :
    value (table s) 13 ⟨2,5,4⟩ = (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨2,5,4⟩ ⟨2,4,4⟩ ⟨2,6,4⟩
    (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨4,-8,8,4⟩,⟨0,-4,4,0⟩)) zeroJ (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_2_4_4 s) (outside (table s) 12 ⟨2,6,4⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_2_5_5 (s : Bool) :
    value (table s) 14 ⟨2,5,5⟩ = (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 13 ⟨2,5,5⟩ ⟨2,5,4⟩ ⟨2,5,6⟩
    (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_2_5_4 s) (outside (table s) 13 ⟨2,5,6⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_15_1_5_5 (s : Bool) :
    value (table s) 15 ⟨1,5,5⟩ = (if s then (⟨4,4,-4,4⟩,⟨-4,4,-4,-4⟩) else (⟨16,0,0,16⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table s) 14 ⟨1,5,5⟩ ⟨0,5,5⟩ ⟨2,5,5⟩
    (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,4,-4,4⟩,⟨-4,4,-4,-4⟩) else (⟨16,0,0,16⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_14_0_5_5 s) (cell_14_2_5_5 s)
    (by cases s <;> decide +kernel)

private theorem cell_16_1_6_5 (s : Bool) :
    value (table s) 16 ⟨1,6,5⟩ = (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 15 ⟨1,6,5⟩ ⟨1,5,5⟩ ⟨1,7,5⟩
    (if s then (⟨4,4,-4,4⟩,⟨-4,4,-4,-4⟩) else (⟨16,0,0,16⟩,⟨8,8,-8,8⟩)) zeroJ (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_15_1_5_5 s) (outside (table s) 15 ⟨1,7,5⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_17_1_6_6 (s : Bool) :
    value (table s) 17 ⟨1,6,6⟩ = (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 16 ⟨1,6,6⟩ ⟨1,6,5⟩ ⟨1,6,7⟩
    (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_16_1_6_5 s) (outside (table s) 16 ⟨1,6,7⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_18_0_6_6 (s : Bool) :
    value (table s) 18 ⟨0,6,6⟩ = (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table s) 17 ⟨0,6,6⟩ ⟨-1,6,6⟩ ⟨1,6,6⟩
    (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_17_m1_6_6 s) (cell_17_1_6_6 s)
    (by cases s <;> decide +kernel)

private theorem cell_2_0_1_m1 (s : Bool) :
    value (table s) 2 ⟨0,1,-1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (table s) 1 ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 1 ⟨0,1,-2⟩ (by decide +kernel)) (cell_1_0_1_0 s)
    (by cases s <;> decide +kernel)

private theorem cell_3_m1_1_m1 (s : Bool) :
    value (table s) 3 ⟨-1,1,-1⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (table s) 2 ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 2 ⟨-2,1,-1⟩ (by decide +kernel)) (cell_2_0_1_m1 s)
    (by cases s <;> decide +kernel)

private theorem cell_4_m1_2_m1 (s : Bool) :
    value (table s) 4 ⟨-1,2,-1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 3 ⟨-1,2,-1⟩ ⟨-1,1,-1⟩ ⟨-1,3,-1⟩
    (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_3_m1_1_m1 s) (outside (table s) 3 ⟨-1,3,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_5_m1_2_0 (s : Bool) :
    value (table s) 5 ⟨-1,2,0⟩ = (⟨-4,0,0,-4⟩,⟨0,-4,4,0⟩) := by
  exact atNamed (table s) 4 ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (⟨-4,0,0,-4⟩,⟨0,-4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_4_m1_2_m1 s) (cell_4_m1_2_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_6_m2_2_0 (s : Bool) :
    value (table s) 6 ⟨-2,2,0⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩) := by
  exact atNamed (table s) 5 ⟨-2,2,0⟩ ⟨-3,2,0⟩ ⟨-1,2,0⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,-4,4,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 5 ⟨-3,2,0⟩ (by decide +kernel)) (cell_5_m1_2_0 s)
    (by cases s <;> decide +kernel)

private theorem cell_7_m2_3_0 (s : Bool) :
    value (table s) 7 ⟨-2,3,0⟩ = (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 6 ⟨-2,3,0⟩ ⟨-2,2,0⟩ ⟨-2,4,0⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩) zeroJ (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_6_m2_2_0 s) (outside (table s) 6 ⟨-2,4,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_m2_3_1 (s : Bool) :
    value (table s) 8 ⟨-2,3,1⟩ = (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩) := by
  exact atNamed (table s) 7 ⟨-2,3,1⟩ ⟨-2,3,0⟩ ⟨-2,3,2⟩
    (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_7_m2_3_0 s) (cell_7_m2_3_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_9_m3_3_1 (s : Bool) :
    value (table s) 9 ⟨-3,3,1⟩ = (⟨0,0,0,0⟩,⟨-12,0,0,-12⟩) := by
  exact atNamed (table s) 8 ⟨-3,3,1⟩ ⟨-4,3,1⟩ ⟨-2,3,1⟩
    zeroJ (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩) (⟨0,0,0,0⟩,⟨-12,0,0,-12⟩)
    (by decide +kernel) (by decide +kernel) (outside (table s) 8 ⟨-4,3,1⟩ (by decide +kernel)) (cell_8_m2_3_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_m3_4_1 (s : Bool) :
    value (table s) 10 ⟨-3,4,1⟩ = (⟨0,-12,12,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 9 ⟨-3,4,1⟩ ⟨-3,3,1⟩ ⟨-3,5,1⟩
    (⟨0,0,0,0⟩,⟨-12,0,0,-12⟩) zeroJ (⟨0,-12,12,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_9_m3_3_1 s) (outside (table s) 9 ⟨-3,5,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_m3_4_2 (s : Bool) :
    value (table s) 11 ⟨-3,4,2⟩ = (⟨0,-12,12,0⟩,⟨4,0,0,4⟩) := by
  exact atNamed (table s) 10 ⟨-3,4,2⟩ ⟨-3,4,1⟩ ⟨-3,4,3⟩
    (⟨0,-12,12,0⟩,⟨0,0,0,0⟩) (⟨4,0,0,4⟩,⟨0,0,0,0⟩) (⟨0,-12,12,0⟩,⟨4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (cell_10_m3_4_1 s) (cell_10_m3_4_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_3_1_1_m1 (s : Bool) :
    value (table s) 3 ⟨1,1,-1⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 2 ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_2_0_1_m1 s) (outside (table s) 2 ⟨2,1,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_4_1_2_m1 (s : Bool) :
    value (table s) 4 ⟨1,2,-1⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 3 ⟨1,2,-1⟩ ⟨1,1,-1⟩ ⟨1,3,-1⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_3_1_1_m1 s) (outside (table s) 3 ⟨1,3,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_5_1_2_0 (s : Bool) :
    value (table s) 5 ⟨1,2,0⟩ = (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)) := by
  exact atNamed (table s) 4 ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩
    (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (if s then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)) (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (cell_4_1_2_m1 s) (cell_4_1_2_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_6_0_2_0 (s : Bool) :
    value (table s) 6 ⟨0,2,0⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 5 ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩
    (⟨-4,0,0,-4⟩,⟨0,-4,4,0⟩) (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_5_m1_2_0 s) (cell_5_1_2_0 s)
    (by cases s <;> decide +kernel)

private theorem cell_7_0_3_0 (s : Bool) :
    value (table s) 7 ⟨0,3,0⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 6 ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,4,0⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,-4,4,-4⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_6_0_2_0 s) (outside (table s) 6 ⟨0,4,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_0_3_1 (s : Bool) :
    value (table s) 8 ⟨0,3,1⟩ = (if s then (⟨4,-4,4,4⟩,⟨4,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨0,-8,8,0⟩)) := by
  exact atNamed (table s) 7 ⟨0,3,1⟩ ⟨0,3,0⟩ ⟨0,3,2⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,-4,4,4⟩,⟨4,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨0,-8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_7_0_3_0 s) (cell_7_0_3_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_9_m1_3_1 (s : Bool) :
    value (table s) 9 ⟨-1,3,1⟩ = (if s then (⟨-4,0,0,-4⟩,⟨0,-8,8,0⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩)) := by
  exact atNamed (table s) 8 ⟨-1,3,1⟩ ⟨-2,3,1⟩ ⟨0,3,1⟩
    (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩) (if s then (⟨4,-4,4,4⟩,⟨4,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨0,-8,8,0⟩)) (if s then (⟨-4,0,0,-4⟩,⟨0,-8,8,0⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (cell_8_m2_3_1 s) (cell_8_0_3_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_m1_4_1 (s : Bool) :
    value (table s) 10 ⟨-1,4,1⟩ = (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 9 ⟨-1,4,1⟩ ⟨-1,3,1⟩ ⟨-1,5,1⟩
    (if s then (⟨-4,0,0,-4⟩,⟨0,-8,8,0⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩)) zeroJ (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_9_m1_3_1 s) (outside (table s) 9 ⟨-1,5,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_m1_4_2 (s : Bool) :
    value (table s) 11 ⟨-1,4,2⟩ = (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) := by
  exact atNamed (table s) 10 ⟨-1,4,2⟩ ⟨-1,4,1⟩ ⟨-1,4,3⟩
    (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_m1_4_1 s) (cell_10_m1_4_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_12_m2_4_2 (s : Bool) :
    value (table s) 12 ⟨-2,4,2⟩ = (if s then (⟨0,-8,8,0⟩,⟨4,-4,4,4⟩) else (⟨0,-8,8,0⟩,⟨-8,-16,16,-8⟩)) := by
  exact atNamed (table s) 11 ⟨-2,4,2⟩ ⟨-3,4,2⟩ ⟨-1,4,2⟩
    (⟨0,-12,12,0⟩,⟨4,0,0,4⟩) (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) (if s then (⟨0,-8,8,0⟩,⟨4,-4,4,4⟩) else (⟨0,-8,8,0⟩,⟨-8,-16,16,-8⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_m3_4_2 s) (cell_11_m1_4_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_m2_5_2 (s : Bool) :
    value (table s) 13 ⟨-2,5,2⟩ = (if s then (⟨-4,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨-16,-16,16,-16⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨-2,5,2⟩ ⟨-2,4,2⟩ ⟨-2,6,2⟩
    (if s then (⟨0,-8,8,0⟩,⟨4,-4,4,4⟩) else (⟨0,-8,8,0⟩,⟨-8,-16,16,-8⟩)) zeroJ (if s then (⟨-4,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨-16,-16,16,-16⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_m2_4_2 s) (outside (table s) 12 ⟨-2,6,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_m2_5_3 (s : Bool) :
    value (table s) 14 ⟨-2,5,3⟩ = (if s then (⟨-4,-4,4,-4⟩,⟨4,-4,4,4⟩) else (⟨-16,-16,16,-16⟩,⟨8,-8,8,8⟩)) := by
  exact atNamed (table s) 13 ⟨-2,5,3⟩ ⟨-2,5,2⟩ ⟨-2,5,4⟩
    (if s then (⟨-4,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨-16,-16,16,-16⟩,⟨0,0,0,0⟩)) (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,-4,4,-4⟩,⟨4,-4,4,4⟩) else (⟨-16,-16,16,-16⟩,⟨8,-8,8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_m2_5_2 s) (cell_13_m2_5_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_6_2_2_0 (s : Bool) :
    value (table s) 6 ⟨2,2,0⟩ = (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 5 ⟨2,2,0⟩ ⟨1,2,0⟩ ⟨3,2,0⟩
    (if s then (⟨0,-4,4,0⟩,⟨0,-4,4,0⟩) else (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩)) zeroJ (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_5_1_2_0 s) (outside (table s) 5 ⟨3,2,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_7_2_3_0 (s : Bool) :
    value (table s) 7 ⟨2,3,0⟩ = (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 6 ⟨2,3,0⟩ ⟨2,2,0⟩ ⟨2,4,0⟩
    (if s then (⟨4,-4,4,4⟩,⟨0,0,0,0⟩) else (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_6_2_2_0 s) (outside (table s) 6 ⟨2,4,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_8_2_3_1 (s : Bool) :
    value (table s) 8 ⟨2,3,1⟩ = (if s then (⟨4,4,-4,4⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩)) := by
  exact atNamed (table s) 7 ⟨2,3,1⟩ ⟨2,3,0⟩ ⟨2,3,2⟩
    (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,4,-4,4⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_7_2_3_0 s) (cell_7_2_3_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_9_1_3_1 (s : Bool) :
    value (table s) 9 ⟨1,3,1⟩ = (⟨8,0,0,8⟩,⟨4,0,0,4⟩) := by
  exact atNamed (table s) 8 ⟨1,3,1⟩ ⟨0,3,1⟩ ⟨2,3,1⟩
    (if s then (⟨4,-4,4,4⟩,⟨4,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨0,-8,8,0⟩)) (if s then (⟨4,4,-4,4⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩)) (⟨8,0,0,8⟩,⟨4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (cell_8_0_3_1 s) (cell_8_2_3_1 s)
    (by cases s <;> decide +kernel)

private theorem cell_10_1_4_1 (s : Bool) :
    value (table s) 10 ⟨1,4,1⟩ = (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 9 ⟨1,4,1⟩ ⟨1,3,1⟩ ⟨1,5,1⟩
    (⟨8,0,0,8⟩,⟨4,0,0,4⟩) zeroJ (⟨8,4,-4,8⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_9_1_3_1 s) (outside (table s) 9 ⟨1,5,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_1_4_2 (s : Bool) :
    value (table s) 11 ⟨1,4,2⟩ = (if s then (⟨8,4,-4,8⟩,⟨4,0,0,4⟩) else (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩)) := by
  exact atNamed (table s) 10 ⟨1,4,2⟩ ⟨1,4,1⟩ ⟨1,4,3⟩
    (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)) (if s then (⟨8,4,-4,8⟩,⟨4,0,0,4⟩) else (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_1_4_1 s) (cell_10_1_4_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_12_0_4_2 (s : Bool) :
    value (table s) 12 ⟨0,4,2⟩ = (if s then (⟨4,4,-4,4⟩,⟨8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 11 ⟨0,4,2⟩ ⟨-1,4,2⟩ ⟨1,4,2⟩
    (if s then (⟨4,0,0,4⟩,⟨4,0,0,4⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) (if s then (⟨8,4,-4,8⟩,⟨4,0,0,4⟩) else (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩)) (if s then (⟨4,4,-4,4⟩,⟨8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_m1_4_2 s) (cell_11_1_4_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_0_5_2 (s : Bool) :
    value (table s) 13 ⟨0,5,2⟩ = (if s then (⟨4,12,-12,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨0,5,2⟩ ⟨0,4,2⟩ ⟨0,6,2⟩
    (if s then (⟨4,4,-4,4⟩,⟨8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,12,-12,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_0_4_2 s) (outside (table s) 12 ⟨0,6,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_0_5_3 (s : Bool) :
    value (table s) 14 ⟨0,5,3⟩ = (if s then (⟨4,12,-12,4⟩,⟨4,4,-4,4⟩) else (⟨0,0,0,0⟩,⟨16,0,0,16⟩)) := by
  exact atNamed (table s) 13 ⟨0,5,3⟩ ⟨0,5,2⟩ ⟨0,5,4⟩
    (if s then (⟨4,12,-12,4⟩,⟨0,0,0,0⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨16,0,0,16⟩,⟨0,0,0,0⟩)) (if s then (⟨4,12,-12,4⟩,⟨4,4,-4,4⟩) else (⟨0,0,0,0⟩,⟨16,0,0,16⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_0_5_2 s) (cell_13_0_5_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_15_m1_5_3 (s : Bool) :
    value (table s) 15 ⟨-1,5,3⟩ = (if s then (⟨0,0,0,0⟩,⟨8,8,-8,8⟩) else (⟨-8,-8,8,-8⟩,⟨0,-16,16,0⟩)) := by
  exact atNamed (table s) 14 ⟨-1,5,3⟩ ⟨-2,5,3⟩ ⟨0,5,3⟩
    (if s then (⟨-4,-4,4,-4⟩,⟨4,-4,4,4⟩) else (⟨-16,-16,16,-16⟩,⟨8,-8,8,8⟩)) (if s then (⟨4,12,-12,4⟩,⟨4,4,-4,4⟩) else (⟨0,0,0,0⟩,⟨16,0,0,16⟩)) (if s then (⟨0,0,0,0⟩,⟨8,8,-8,8⟩) else (⟨-8,-8,8,-8⟩,⟨0,-16,16,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_14_m2_5_3 s) (cell_14_0_5_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_16_m1_6_3 (s : Bool) :
    value (table s) 16 ⟨-1,6,3⟩ = (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 15 ⟨-1,6,3⟩ ⟨-1,5,3⟩ ⟨-1,7,3⟩
    (if s then (⟨0,0,0,0⟩,⟨8,8,-8,8⟩) else (⟨-8,-8,8,-8⟩,⟨0,-16,16,0⟩)) zeroJ (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_15_m1_5_3 s) (outside (table s) 15 ⟨-1,7,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_17_m1_6_4 (s : Bool) :
    value (table s) 17 ⟨-1,6,4⟩ = (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table s) 16 ⟨-1,6,4⟩ ⟨-1,6,3⟩ ⟨-1,6,5⟩
    (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_16_m1_6_3 s) (cell_16_m1_6_5 s)
    (by cases s <;> decide +kernel)

private theorem cell_9_3_3_1 (s : Bool) :
    value (table s) 9 ⟨3,3,1⟩ = (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 8 ⟨3,3,1⟩ ⟨2,3,1⟩ ⟨4,3,1⟩
    (if s then (⟨4,4,-4,4⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩)) zeroJ (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_8_2_3_1 s) (outside (table s) 8 ⟨4,3,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_10_3_4_1 (s : Bool) :
    value (table s) 10 ⟨3,4,1⟩ = (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 9 ⟨3,4,1⟩ ⟨3,3,1⟩ ⟨3,5,1⟩
    (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_9_3_3_1 s) (outside (table s) 9 ⟨3,5,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_11_3_4_2 (s : Bool) :
    value (table s) 11 ⟨3,4,2⟩ = (if s then (⟨4,8,-8,4⟩,⟨4,0,0,4⟩) else (⟨12,0,0,12⟩,⟨0,-4,4,0⟩)) := by
  exact atNamed (table s) 10 ⟨3,4,2⟩ ⟨3,4,1⟩ ⟨3,4,3⟩
    (if s then (⟨4,8,-8,4⟩,⟨0,0,0,0⟩) else (⟨12,0,0,12⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,4⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨4,8,-8,4⟩,⟨4,0,0,4⟩) else (⟨12,0,0,12⟩,⟨0,-4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_10_3_4_1 s) (cell_10_3_4_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_12_2_4_2 (s : Bool) :
    value (table s) 12 ⟨2,4,2⟩ = (if s then (⟨8,8,-8,8⟩,⟨4,4,-4,4⟩) else (⟨16,8,-8,16⟩,⟨8,0,0,8⟩)) := by
  exact atNamed (table s) 11 ⟨2,4,2⟩ ⟨1,4,2⟩ ⟨3,4,2⟩
    (if s then (⟨8,4,-4,8⟩,⟨4,0,0,4⟩) else (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩)) (if s then (⟨4,8,-8,4⟩,⟨4,0,0,4⟩) else (⟨12,0,0,12⟩,⟨0,-4,4,0⟩)) (if s then (⟨8,8,-8,8⟩,⟨4,4,-4,4⟩) else (⟨16,8,-8,16⟩,⟨8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_11_1_4_2 s) (cell_11_3_4_2 s)
    (by cases s <;> decide +kernel)

private theorem cell_13_2_5_2 (s : Bool) :
    value (table s) 13 ⟨2,5,2⟩ = (if s then (⟨-12,4,-4,-12⟩,⟨0,0,0,0⟩) else (⟨-16,16,-16,-16⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 12 ⟨2,5,2⟩ ⟨2,4,2⟩ ⟨2,6,2⟩
    (if s then (⟨8,8,-8,8⟩,⟨4,4,-4,4⟩) else (⟨16,8,-8,16⟩,⟨8,0,0,8⟩)) zeroJ (if s then (⟨-12,4,-4,-12⟩,⟨0,0,0,0⟩) else (⟨-16,16,-16,-16⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_12_2_4_2 s) (outside (table s) 12 ⟨2,6,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_14_2_5_3 (s : Bool) :
    value (table s) 14 ⟨2,5,3⟩ = (if s then (⟨-12,4,-4,-12⟩,⟨-4,4,-4,-4⟩) else (⟨-16,16,-16,-16⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table s) 13 ⟨2,5,3⟩ ⟨2,5,2⟩ ⟨2,5,4⟩
    (if s then (⟨-12,4,-4,-12⟩,⟨0,0,0,0⟩) else (⟨-16,16,-16,-16⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,4,-4,-4⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨-12,4,-4,-12⟩,⟨-4,4,-4,-4⟩) else (⟨-16,16,-16,-16⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_13_2_5_2 s) (cell_13_2_5_4 s)
    (by cases s <;> decide +kernel)

private theorem cell_15_1_5_3 (s : Bool) :
    value (table s) 15 ⟨1,5,3⟩ = (⟨0,16,-16,0⟩,⟨-8,8,-8,-8⟩) := by
  exact atNamed (table s) 14 ⟨1,5,3⟩ ⟨0,5,3⟩ ⟨2,5,3⟩
    (if s then (⟨4,12,-12,4⟩,⟨4,4,-4,4⟩) else (⟨0,0,0,0⟩,⟨16,0,0,16⟩)) (if s then (⟨-12,4,-4,-12⟩,⟨-4,4,-4,-4⟩) else (⟨-16,16,-16,-16⟩,⟨8,8,-8,8⟩)) (⟨0,16,-16,0⟩,⟨-8,8,-8,-8⟩)
    (by decide +kernel) (by decide +kernel) (cell_14_0_5_3 s) (cell_14_2_5_3 s)
    (by cases s <;> decide +kernel)

private theorem cell_16_1_6_3 (s : Bool) :
    value (table s) 16 ⟨1,6,3⟩ = (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table s) 15 ⟨1,6,3⟩ ⟨1,5,3⟩ ⟨1,7,3⟩
    (⟨0,16,-16,0⟩,⟨-8,8,-8,-8⟩) zeroJ (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (cell_15_1_5_3 s) (outside (table s) 15 ⟨1,7,3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem cell_17_1_6_4 (s : Bool) :
    value (table s) 17 ⟨1,6,4⟩ = (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨-8,8,-8,-8⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table s) 16 ⟨1,6,4⟩ ⟨1,6,3⟩ ⟨1,6,5⟩
    (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) (if s then (⟨0,0,0,0⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨-8,8,-8,-8⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (cell_16_1_6_3 s) (cell_16_1_6_5 s)
    (by cases s <;> decide +kernel)

private theorem cell_18_0_6_4 (s : Bool) :
    value (table s) 18 ⟨0,6,4⟩ = (if s then (⟨-8,8,-8,-8⟩,⟨-8,8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table s) 17 ⟨0,6,4⟩ ⟨-1,6,4⟩ ⟨1,6,4⟩
    (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,-8,8,8⟩,⟨8,8,-8,8⟩)) (if s then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨-8,8,-8,-8⟩,⟨8,8,-8,8⟩)) (if s then (⟨-8,8,-8,-8⟩,⟨-8,8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (cell_17_m1_6_4 s) (cell_17_1_6_4 s)
    (by cases s <;> decide +kernel)

theorem pattern (s d : Bool) :
    value (table s) 18 (port d) = if d = s then bright d else zeroJ := by
  cases d
  · rw [show port false = ⟨0,6,6⟩ from rfl,cell_18_0_6_6]
    cases s <;> rfl
  · rw [show port true = ⟨0,6,4⟩ from rfl,cell_18_0_6_4]
    cases s <;> rfl

end Ports364
