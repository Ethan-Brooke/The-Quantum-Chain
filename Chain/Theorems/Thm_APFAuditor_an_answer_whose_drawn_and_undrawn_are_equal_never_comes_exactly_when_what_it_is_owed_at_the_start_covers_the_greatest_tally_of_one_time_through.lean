/-
name: APFAuditor_an_answer_whose_drawn_and_undrawn_are_equal_never_comes_exactly_when_what_it_is_owed_at_the_start_covers_the_greatest_tally_of_one_time_through
title: An answer whose drawn and undrawn are equal never comes exactly when what is owed at the start covers the greatest tally of one time through
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. high: when an answer comes, its drawn less undrawn stands above what was owed at the start, and above every earlier tally.
 2. noSecond: an answer whose drawn and undrawn are equal does not come after the first time through.
 3. exactGuard: it never comes, exactly when what is owed to it at the start is as great as each of its tallies in one time through.
 4. duplicate: of three steps in a row of the marks of an account, the first two or the last two show the same answer.
note: Of lists alone. That something is owed at the start would need its own source and its own price (Auditor 294). 4 is of every step of the marks, and not of one step for each answer. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount

set_option autoImplicit false

namespace APFAuditor.X294

open APFSib.ClosingOnTheOccupant

variable {k : ℕ} (A : List (Fin k × Bool)) (ha : 0 < A.length) (d : Fin k → ℕ)

/-- An emission sets a strict new high, above the initial debt and
above every earlier signed prefix for this answer. -/
theorem high (o : Fin k) (t : ℕ) (hit : coming A ha d t = some o) :
    (d o : ℤ) < tally A ha o (t+1) ∧
    ∀ s ≤ t, tally A ha o s < tally A ha o (t+1) := by
  obtain ⟨x,y,z⟩ := (coming_iff A ha d t o).mp hit
  have c := comings_are_the_tally A ha d o t
  have inc : tally A ha o (t+1) = tally A ha o t + 1 := by
    rw [tally_next]; simp [worth,x,y]
  refine ⟨by omega,fun s hs => ?_⟩
  have cs := comings_are_the_tally A ha d o s
  have le : comings (coming A ha d) (some o) s ≤ comings (coming A ha d) (some o) t :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hs))
  omega

/-- A cancelled label can fire only in the first traversal. -/
theorem noSecond (o : Fin k) (z : net A o = 0) (t : ℕ) (ht : A.length ≤ t) :
    coming A ha d t ≠ some o := by
  intro hit
  have q := (high A ha d o t hit).2 (t+1-A.length) (by omega)
  have u := tally_through A ha o (t+1-A.length)
  rw [Nat.sub_add_cancel (by omega),z] at u
  omega

/-- Sharp all-time guard for a cancelled answer. -/
theorem exactGuard (o : Fin k) (z : net A o = 0) :
    (∀ t, coming A ha d t ≠ some o) ↔
    ∀ s ≤ A.length, tally A ha o s ≤ (d o : ℤ) := by
  constructor
  · intro h s _
    have none : comings (coming A ha d) (some o) s = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => h t)
    have e := comings_are_the_tally A ha d o s
    omega
  · intro h t hit
    by_cases u : A.length ≤ t
    · exact noSecond A ha d o z t u hit
    · exact (not_lt_of_ge (h (t+1) (by omega))) (high A ha d o t hit).1

/-- Regardless of period, consecutive physical ticks in the implementation
cannot show an alternating triple. This does not apply to sampling every
other tick or to counting only successive emissions. -/
theorem duplicate (t : ℕ) :
    let m := APFSib.ClosingOnTheOccupant.marksOf A ha d
    m.comes t = m.comes (t+1) ∨ m.comes (t+1) = m.comes (t+2) := by
  dsimp only [APFSib.ClosingOnTheOccupant.marksOf]
  simp only [drawnAs_comes]
  rcases Nat.even_or_odd' t with ⟨q,h|h⟩
  · left; rw [show t / 2 = (t+1)/2 by omega]
  · right; rw [show (t+1)/2 = (t+2)/2 by omega]

end APFAuditor.X294
