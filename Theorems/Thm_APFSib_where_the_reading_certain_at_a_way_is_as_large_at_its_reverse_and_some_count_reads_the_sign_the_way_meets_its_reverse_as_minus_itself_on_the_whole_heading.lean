/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_where_the_reading_certain_at_a_way_is_as_large_at_its_reverse_and_some_count_reads_the_sign_the_way_meets_its_reverse_as_minus_itself_on_the_whole_heading
title: Piece 1 of the condition, on one reading of the table. Take a table entry as what the reading that is
 certain at one way counts on another. Where that reading is as large at the way's reverse as at the way, the
 way meets its reverse as itself or as minus itself. Where it is not as itself, it is as minus itself, and
 the common knock carries that to every way on the heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 16:49 Pacific: "proceed". A direction, NOT a ruling. The ruling
 record of 19 November 05:56 HST: u and -u are the places where one two-sided reading is certain and where it
 is impossible. This seat's file of 16:30 on the condition in two pieces. This seat's definitions of
 1 December, imported.
status: PROVED, of any whole-number table on pairs of unit ways with the hypotheses named. The hypotheses are
 readings, NOT rulings and NOT typed forms of an input: that a table entry is what the reading certain at one
 way counts on another; that a way's reverse is at the same own place, so the reading is as large there; and
 that some count reads the sign. No form of an input is typed or proposed.
statement: in words.
 1. (a_way_whose_reading_is_as_large_at_its_reverse_meets_its_reverse_as_itself_or_as_minus_itself) If what
    a way counts with its reverse, taken twice over, is what it counts with itself, taken twice over, then it
    counts with its reverse what it counts with itself, or minus that.
 2. (the_common_knock_carries_what_a_way_counts_with_itself_and_with_its_reverse_along_the_heading) Where
    the common knock keeps the table, a way's knock counts with itself and with its own reverse what the way
    does.
 3. (where_the_reading_is_as_large_at_the_reverse_and_reads_the_sign_every_way_on_the_heading_meets_its_reverse_as_minus_itself)
    Where the common knock keeps the table, the reading is as large at a way's reverse, and the way does not
    count with its reverse what it counts with itself: the way, its knock, its reverse and its knock back
    each meet their reverse as minus themselves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.CertainAndTheSign

open APFSib.UnitWays

/-- Statement 1. -/
theorem a_way_whose_reading_is_as_large_at_its_reverse_meets_its_reverse_as_itself_or_as_minus_itself
    (s c : ℤ) (hcert : s * s = c * c) : s = c ∨ s = -c := by
  have h0 : (s - c) * (s + c) = 0 := by linear_combination hcert
  rcases mul_eq_zero.mp h0 with h | h
  · left; linarith
  · right; linarith

/-- Statement 2. -/
theorem the_common_knock_carries_what_a_way_counts_with_itself_and_with_its_reverse_along_the_heading
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (v : UWay) :
    P (knockU v) (knockU v) = P v v ∧ P (oppU (knockU v)) (knockU v) = P (oppU v) v := by
  have ok : ∀ x : UWay, oppU (knockU x) = knockU (oppU x) := by decide
  refine ⟨hk v v, ?_⟩
  rw [ok v]
  exact hk (oppU v) v

/-- Statement 3. -/
theorem where_the_reading_is_as_large_at_the_reverse_and_reads_the_sign_every_way_on_the_heading_meets_its_reverse_as_minus_itself
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (v : UWay)
    (hcert : P (oppU v) v * P (oppU v) v = P v v * P v v) (hread : P (oppU v) v ≠ P v v) :
    P (oppU v) v = -P v v ∧
      P (oppU (knockU v)) (knockU v) = -P (knockU v) (knockU v) ∧
      P (oppU (oppU v)) (oppU v) = -P (oppU v) (oppU v) ∧
      P (oppU (knockU (oppU v))) (knockU (oppU v)) = -P (knockU (oppU v)) (knockU (oppU v)) := by
  have h1 : P (oppU v) v = -P v v := by
    rcases a_way_whose_reading_is_as_large_at_its_reverse_meets_its_reverse_as_itself_or_as_minus_itself
      _ _ hcert with h | h
    · exact absurd h hread
    · exact h
  have step := the_common_knock_carries_what_a_way_counts_with_itself_and_with_its_reverse_along_the_heading P hk
  have h2 : P (oppU (knockU v)) (knockU v) = -P (knockU v) (knockU v) := by
    rw [(step v).2, (step v).1]; exact h1
  have k2 : ∀ x : UWay, knockU (knockU x) = oppU x := by decide
  have h3 : P (oppU (oppU v)) (oppU v) = -P (oppU v) (oppU v) := by
    have a := step (knockU v)
    rw [k2 v] at a
    rw [a.2, a.1]; exact h2
  have h4 : P (oppU (knockU (oppU v))) (knockU (oppU v)) = -P (knockU (oppU v)) (knockU (oppU v)) := by
    rw [(step (oppU v)).2, (step (oppU v)).1]; exact h3
  exact ⟨h1, h2, h3, h4⟩

end APFSib.CertainAndTheSign
