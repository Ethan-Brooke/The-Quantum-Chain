/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_second_knock_decides_whether_an_unaided_ring_can_reach_a_two_knock_return
title: The second knock decides whether a ring can reach a two-knock return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The native modulator reading law and the two-knock question of Sib 320.
status: Checked on the Boolean readings of the original modulator.
statement: A two-knock return occurs at some later reading exactly when it
 occurs at the reading after two knocks. A single marked interior cell gives
 an explicit starting reading that enters a returning sector.
note: No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_knocks_return_a_ring_reading_exactly_at_four_states

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper5.K1.SideAndRing (knock)
open APFMark.Inside

/-- After two initial knocks, every reading repeats in four further knocks. -/
theorem sixReads : ∀ x : APFPaper5.K1.SideAndRing.St,
    knock (knock (knock (knock (knock (knock x))))) = knock (knock x) := by
  decide +kernel

/-- Waiting any number of native knocks gives a two-knock return exactly
when the reading at the second knock already has that property. -/
theorem eventualReading (x : APFPaper5.K1.SideAndRing.St) :
    (∃ n : ℕ, knock (knock (knock^[n] x)) = knock^[n] x) ↔
      knock (knock (knock (knock x))) = knock (knock x) := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact congrArg (fun y => knock (knock y)) h
    | succ n ih =>
      rw [Function.iterate_succ_apply] at h
      have arrived := congrArg knock (ih (knock x) h)
      exact arrived.symm.trans (sixReads x)
  · intro h
    exact ⟨2, h⟩

/-- This criterion applies to the original modulator wire with its own
feedback. All terms are readings of that modulator at their indicated cuts. -/
theorem nativeEventual (z : St modulator) :
    (∃ n : ℕ,
      readsCell ((knockIn cellIn)^[2] ((knockIn cellIn)^[n] z)) =
      readsCell ((knockIn cellIn)^[n] z)) ↔
      readsCell ((knockIn cellIn)^[4] z) = readsCell ((knockIn cellIn)^[2] z) := by
  simp only [knocks_given_the_cell_read_as_the_archives_knocks]
  exact eventualReading (readsCell z)

/-- One marked interior cell, in the second position, reaches the blank
reading after two knocks. The launch itself fails the two-knock comparison. -/
theorem entersFromOneCell :
    let x : APFPaper5.K1.SideAndRing.St := (false, fun j => decide (j.val = 1))
    let blank : APFPaper5.K1.SideAndRing.St := (false, fun _ => false)
    x ≠ blank ∧ knock (knock x) = blank ∧ knock (knock blank) = blank := by
  decide +kernel

/-- Moving that single marked cell from the second to the first position gives the
same starting feedback, but no number of ordinary knocks reaches a two-knock return. -/
theorem firstCellNeverEnters :
    let x : APFPaper5.K1.SideAndRing.St := (false, fun j => decide (j.val = 0))
    ¬∃ n : ℕ, knock (knock (knock^[n] x)) = knock^[n] x := by
  dsimp only
  rw [eventualReading]
  decide +kernel

end Seeker.Ring109
