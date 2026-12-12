/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_two_knocks_return_a_ring_reading_exactly_at_four_states
title: The four readings of one modulator that return under two knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 320, the native modulator, and the existing one-knock reading theorem
status: theorem on the supplied original modulator
statement: The feedback bit and the ring readings return exactly at four states.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper5.K1.SideAndRing (knock)
open APFMark.Inside

/-- The finite classification uses the native feedback bit followed by eight ring cells. -/
theorem readingFixed : ∀ z : APFPaper5.K1.SideAndRing.St,
    knock (knock z) = z ↔ z ∈
      ([(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))] : List APFPaper5.K1.SideAndRing.St) := by
  decide +kernel

/-- Two executed modulator knocks give the same feedback and ring readings exactly
at the four stated patterns. The place's listed cell is separate. -/
theorem nativeFixed (z : St modulator) :
    readsCell (knockIn cellIn (knockIn cellIn z)) = readsCell z ↔ readsCell z ∈
      ([(false, fun _ => false), (false, fun _ => true), (true, fun _ => false),
        (true, fun j : Fin 8 => decide (j.val % 4 ≠ 0))] : List APFPaper5.K1.SideAndRing.St) := by
  rw [a_knock_given_the_cell_reads_as_the_archives_knock,
    a_knock_given_the_cell_reads_as_the_archives_knock]
  exact readingFixed (readsCell z)

end Seeker.Ring109
