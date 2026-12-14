/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_a_signed_second_clock_moment_cannot_be_written_by_a_word_of_raw_carries
title: Raw carries preserve nonnegative counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Anchor139; Builder pass 608, section 3.
statement: Raw carries preserve nonnegative counts. A signed operation changes the second coefficient of the clock drawing.
-/
import Definitions.Def_APFSeeker_TheSelectiveSignOnTheSecondClockMoment

set_option autoImplicit false

namespace Seeker.Anchor139

open APFOriented APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145

theorem signedMoment (x : Bool × Bool) :
    signSecond x (restMoments x) = opposedRest x := by
  rcases x with ⟨a,b⟩
  funext y
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem carryNonneg (f : Bool × Bool → Bool × Bool) (c : Drawing (Bool × Bool))
    (h : ∀ y, 0 ≤ c y) : ∀ y, 0 ≤ carry f c y := by
  intro y
  apply Finset.sum_nonneg
  intro x _
  split
  · exact h x
  · exact le_rfl

private theorem restNonneg (x y : Bool × Bool) : 0 ≤ restMoments x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem opposedAtSecond (x : Bool × Bool) :
    opposedRest x (knock (knock x)) = -1 := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem wordNonneg (w : List (Bool × Bool → Bool × Bool))
    (c : Drawing (Bool × Bool)) (h : ∀ y, 0 ≤ c y) :
    ∀ y, 0 ≤ w.foldl (fun d f => carry f d) c y := by
  induction w generalizing c with
  | nil => exact h
  | cons f w ih => exact ih _ (carryNonneg f c h)

/-- Even non-invertible relabellings and arbitrary finite strings of them
cannot write the selective sign in the original R145 signed drawing. -/
theorem noCarryWord (x y : Bool × Bool) (w : List (Bool × Bool → Bool × Bool)) :
    w.foldl (fun d f => carry f d) (restMoments x) ≠ opposedRest y := by
  intro eq
  have h := wordNonneg w (restMoments x) (restNonneg x) (knock (knock y))
  rw [eq, opposedAtSecond] at h
  contradiction

end Seeker.Anchor139
