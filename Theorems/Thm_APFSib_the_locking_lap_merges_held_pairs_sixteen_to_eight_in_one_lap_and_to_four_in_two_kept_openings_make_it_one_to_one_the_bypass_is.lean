/-
APF Foundation Ledger — theorem node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_the_locking_lap_merges_held_pairs_sixteen_to_eight_in_one_lap_and_to_four_in_two_kept_openings_make_it_one_to_one_the_bypass_is
title: The locking lap merges held pairs, sixteen to eight in one lap and to four in two; kept openings make it one
 to one; the bypass is
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:44 Pacific: "See msgs", on Seeker 197. The author's ruling of 18 November
 (a process that keeps no record erases nothing held; "keeps no record" means no record anywhere; a named reading in
 the K layer, not an input). Used: this file's definitions only. Basis line: built against master 0945ba8, BASIS
 58; bears on Seeker 197's locking lap and the 18 November reading; no counted end imports it.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. The lap is Seeker 197's, on the two rings' held phases, as his replay asserts it.
 1. (openings_are_the_weights_not_nought) Each heading is open just when its weight is not nought; the two weights
    always add to 8.
 2. (the_lap_merges_held_pairs) One lap takes the held pairs (0, 2) and (0, 3) to one pair; it has eight ends from
    sixteen starts.
 3. (two_laps_lock) After two laps the relative phase is nought and the weights are (8, 0), from every start; two
    laps have four ends from sixteen starts. A locked pair stays locked.
 4. (the_bypass_is_one_to_one) The bypass lap is one to one: sixteen ends.
 5. (kept_openings_make_the_lap_one_to_one) The lap together with its two openings is one to one: from the end and
    the openings the start can be read back.
 6. (the_locking_lap_erases_unless_it_keeps_the_openings) So: the lap erases held distinctions, which the bypass
    does not, and keeping the two openings is enough to undo that.
note: Read with the 18 November ruling: a process that keeps no record anywhere erases nothing held. Seeker 197
 bills the lap at 3 epsilon flat, with no new address. So either the lap keeps a record somewhere the bill does not
 show, or the supplied B06 world does not meet that reading on this receiver. Keeping the openings would be such a
 record; Seeker 197's realCuts says no fixed grid word writes them into the grid from those cuts. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheLockingLapOfSeeker197OnTheTwoRingsPhasesTheOpeningsTheWeightsAndTheBypass

set_option autoImplicit false

namespace APFSib.Locking

/-- 1. Each heading is open just when its weight is not nought; the weights add to 8. -/
theorem openings_are_the_weights_not_nought : ∀ s : ZMod 4 × ZMod 4,
    (openOne s = true ↔ (weightsOf s).1 ≠ 0) ∧ (openTwo s = true ↔ (weightsOf s).2 ≠ 0) ∧
      (weightsOf s).1 + (weightsOf s).2 = 8 := by
  decide

/-- 2. One lap merges held pairs: eight ends from sixteen starts. -/
theorem the_lap_merges_held_pairs :
    lap (0, 2) = lap (0, 3) ∧ ((0, 2) : ZMod 4 × ZMod 4) ≠ (0, 3) ∧ (Finset.univ.image lap).card = 8 := by
  decide

/-- 3. After two laps the relative phase is nought and the weights are (8, 0); four ends; a locked pair stays. -/
theorem two_laps_lock :
    (∀ s : ZMod 4 × ZMod 4, relPhase (lap (lap s)) = 0 ∧ weightsOf (lap (lap s)) = (8, 0)) ∧
      (Finset.univ.image (fun s => lap (lap s))).card = 4 ∧
      ∀ s : ZMod 4 × ZMod 4, relPhase s = 0 → relPhase (lap s) = 0 := by
  decide

/-- 4. The bypass is one to one. -/
theorem the_bypass_is_one_to_one :
    Function.Injective bypassLap ∧ (Finset.univ.image bypassLap).card = 16 := by
  refine ⟨?_, by decide⟩
  intro s t h
  simp only [bypassLap, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- 5. The lap with its two openings kept is one to one. -/
theorem kept_openings_make_the_lap_one_to_one :
    Function.Injective (fun s : ZMod 4 × ZMod 4 => (lap s, openOne s, openTwo s)) := by
  intro s t h
  revert s t
  decide

/-- 6. **The locking lap erases held distinctions; the bypass does not; keeping the openings undoes it.** -/
theorem the_locking_lap_erases_unless_it_keeps_the_openings :
    ¬ Function.Injective lap ∧ Function.Injective bypassLap ∧
      Function.Injective (fun s : ZMod 4 × ZMod 4 => (lap s, openOne s, openTwo s)) := by
  refine ⟨fun hinj => ?_, the_bypass_is_one_to_one.1, kept_openings_make_the_lap_one_to_one⟩
  obtain ⟨he, hne, -⟩ := the_lap_merges_held_pairs
  exact hne (hinj he)

end APFSib.Locking
