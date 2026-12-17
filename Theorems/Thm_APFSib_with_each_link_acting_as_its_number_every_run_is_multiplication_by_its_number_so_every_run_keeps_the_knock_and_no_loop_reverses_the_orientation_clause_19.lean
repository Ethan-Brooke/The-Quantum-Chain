/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_with_each_link_acting_as_its_number_every_run_is_multiplication_by_its_number_so_every_run_keeps_the_knock_and_no_loop_reverses_the_orientation_clause_19
title: With each link acting as its number, every run is multiplication by its number; so every run keeps the
 knock, transport along a run leaves every run's map as it is, and no loop reverses the orientation (clause 19)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 14:46 Pacific: "Do them all in order" (the re-walk of Paper 5's 32 clauses at
 BASIS 59, first of four). Built on row 933 (the circle's end of record under record 191: a link acts as the number
 of the ways it carries) and the crossings' definitions (hopMap, runMap, runNum).
status: PROVED (standard axioms).
statement: in words. Every link acts as its number (record 191's reading of call 8); walking back σ is any map of
 the calculus (so none or the mirror).
 1. Walking back done twice is no change.
 2. A hop, forward or back, is multiplication by its number (its map at one).
 3. A run's map is multiplication by the run's number.
 4. Every run keeps the knock: its map of i times a number is i times its map of the number.
 5. Transport along a run leaves every run's map as it is: any two runs' maps commute.
 6. No run reverses the orientation: a run whose map of i times a number were the mirror of i times its map of the
    number would send every number to nought.
 7. (Control.) A link that crosses by a number times the mirror reverses the knock, so 6 rests on the links acting
    as their numbers.
note: What it shows for clause 19. The Supplement's Theorem 23.12 says the local orientation system has trivial
 monodromy, mu = 1 on loops of coherent continuations, and proves it from closed-world record completeness. Here the
 coherent continuations are the runs of the circle's end of record, and the orientation is which of i and its
 mirror the knock is. By 3 and 5 transport along any run is the identity on every run's map, so mu = 1 on every
 loop, and more: on every pair of runs with one end. The route is not the Supplement's: no reversing link exists
 because every link acts as its number (record 191, counted under call 8), not because a reversal would be charged.
 Row 933's statement 1 already says 4 link by link. Research row: not an installed count change (record 196). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward

set_option autoImplicit false

namespace APFSib.OrientationMonodromy

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented

/-- 1. Walking back done twice is no change. -/
theorem a_walk_back_done_twice_is_none (σ : GaussianInt →+* GaussianInt) (z : GaussianInt) : σ (σ z) = z := by
  rcases APFOccupant.Test.a_walk_back_is_no_change_or_the_mirror σ with h | h
  · rw [h, h]
  · rw [h, h]; exact star_star z

/-- 2. A hop, forward or back, is multiplication by its number. -/
theorem a_hop_is_multiplication_by_its_number {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (h : L × Bool) (z : GaussianInt) :
    hopMap cross σ h z = hopMap cross σ h 1 * z := by
  rcases h with ⟨l, b⟩
  cases b
  · simp only [hopMap, Bool.false_eq_true, if_false, map_one]
    rw [hact, hact, mul_one, map_mul, a_walk_back_done_twice_is_none]
  · simp only [hopMap, if_true]
    rw [hact, hact, mul_one]

/-- 3. A run's map is multiplication by the run's number. -/
theorem a_runs_map_is_multiplication_by_its_number {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (w : List (L × Bool)) (z : GaussianInt) :
    runMap cross σ w z = runNum cross σ w * z := by
  induction w generalizing z with
  | nil => simp [runMap, runNum]
  | cons h w ih =>
    simp only [runNum, runMap, Function.comp_apply]
    rw [a_hop_is_multiplication_by_its_number cross carried hact σ h,
      a_hop_is_multiplication_by_its_number cross carried hact σ h (runMap cross σ w 1), ih z, ih 1, mul_one,
      mul_assoc]

/-- 4. Every run keeps the knock. -/
theorem every_run_keeps_the_knock {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (w : List (L × Bool)) (z : GaussianInt) :
    runMap cross σ w (iG * z) = iG * runMap cross σ w z := by
  rw [a_runs_map_is_multiplication_by_its_number cross carried hact σ w,
    a_runs_map_is_multiplication_by_its_number cross carried hact σ w]
  ring

/-- 5. Transport along a run leaves every run's map as it is: any two runs' maps commute. -/
theorem transport_along_a_run_leaves_every_runs_map_as_it_is {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (v w : List (L × Bool)) (z : GaussianInt) :
    runMap cross σ v (runMap cross σ w z) = runMap cross σ w (runMap cross σ v z) := by
  simp only [a_runs_map_is_multiplication_by_its_number cross carried hact σ]
  ring

/-- 6. No run reverses the orientation. -/
theorem no_run_reverses_the_orientation {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (w : List (L × Bool))
    (hrev : ∀ z, runMap cross σ w (iG * z) = star iG * runMap cross σ w z) (z : GaussianInt) :
    runMap cross σ w z = 0 := by
  have h1 := hrev z
  rw [every_run_keeps_the_knock cross carried hact σ w z] at h1
  have hs : star iG = -iG := by ext <;> rfl
  rw [hs] at h1
  have h2 : (2 * iG) * runMap cross σ w z = 0 := by linear_combination h1
  have h3 : (2 * iG : GaussianInt) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.im h0
    simp [iG] at this
  exact (mul_eq_zero.mp h2).resolve_left h3

/-- 7. (Control.) A link that crosses by a number times the mirror reverses the knock. -/
theorem a_link_crossing_by_a_number_times_the_mirror_reverses_the_knock (c z : GaussianInt) :
    c * star (iG * z) = star iG * (c * star z) := by
  rw [star_mul']
  ring

end APFSib.OrientationMonodromy
