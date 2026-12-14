/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_TheAxisTestForHeldRingAndOriginalService
title: Axis test in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, AxisTest138.lean and its original source and build records.
statement: The two columns are the images of the original unit headings.
-/
import Theorems.Thm_APFSeeker_the_ring_response_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSib_an_additive_map_that_goes_with_the_quarter_turn_doubles_the_weight_opens_both_sides_and_comes_back_in_three_is_the_turn_to_the_next_axis_up_to_a_common_turn_an_arm_turn_and_sense

set_option autoImplicit false

namespace Seeker.AxisTest138

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFSib.Links Matrix

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89)

open Seeker.RingResponse138 (reading ports)

def first : Num4 := ⟨1, 0, 0, 0⟩

def second : Num4 := ⟨0, 0, 1, 0⟩

/-- The two columns are the images of the original unit headings. -/
noncomputable def matrixOf (f : Num4 → Num4) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun r => ![ports (f first) r, ports (f second) r]

end Seeker.AxisTest138
