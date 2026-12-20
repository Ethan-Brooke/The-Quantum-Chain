/-
APF Foundation Ledger — private research, Seeker 231A
name: APFSeeker_the_two_global_turn_laws_allow_a_nonlinear_reading_to_remember_a_discarded_corner
title: A sign controlled by another corner preserves both turn laws and magnitude but can split actual raw pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565 and 566, rows 556 and 557, Seeker 231.
statement: A sign controlled by another corner preserves both turn laws and magnitude but can split actual raw pairs.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_a_reading_forgets_which_way_turned_in_context_exactly_if_it_factors_through_the_fold

set_option autoImplicit false

namespace Seeker.Mixed231

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

theorem invariant (y : Joint) :
    twist (knockA y) = twist y ∧ twist (knockB y) = twist y := by
  constructor <;> simp only [twist,knockA,knockB] <;> ring

theorem covariance (x : Raw4) :
    mixed (knockFirst x) = ⟨0,1⟩ * mixed x ∧
    mixed (knockSecond x) = ⟨0,1⟩ * mixed x := by
  simp only [mixed,knockFirst,knockSecond,fold_knockA,fold_knockB,
    (invariant x.b11).1,(invariant x.b11).2]
  split <;> simp

theorem magnitude (x : Raw4) :
    (mixed x = fold x.b00 ∨ mixed x = -fold x.b00) ∧
    (mixed x).re ^ 2 + (mixed x).im ^ 2 = (fold x.b00).re ^ 2 + (fold x.b00).im ^ 2 := by
  unfold mixed
  split <;> simp

/-- The discrepancy is invisible even on the whole subspace with the first corner missing. -/
theorem isolated (x y z : Joint) :
    mixed (alone x) = fold x ∧ mixed (off x y z) = 0 := by
  constructor
  · change (if twist emptyBlock < 0 then -fold x else fold x) = fold x
    exact if_neg (by decide)
  · change (if twist z < 0 then -fold emptyBlock else fold emptyBlock) = 0
    split <;> decide

theorem twoPairs :
    let a : Num4 := ⟨2,1,2,1⟩
    let b : Num4 := ⟨1,0,1,0⟩
    pairOf a b = pairOf b a ∧
    mixed (raw4 a b) = ⟨2,1⟩ ∧ mixed (raw4 b a) = -⟨2,1⟩ ∧
    mixed (raw4 a b) ≠ mixed (raw4 b a) := by
  intro a b
  refine ⟨?_,?_,?_,?_⟩
  · rw [← the_fold_of_the_raw_pair_is_the_paper_6_pair,← the_fold_of_the_raw_pair_is_the_paper_6_pair]
    rfl
  · rfl
  · rfl
  · change (⟨2,1⟩ : GaussianInt) ≠ -⟨2,1⟩
    decide

theorem noContext : ¬stableInContext mixed := by
  intro h
  exact twoPairs.2.2.2 (samePairs mixed h _ _ _ _ twoPairs.1)

theorem notAdditive : ¬ ∀ x y, mixed (sum4 x y) = mixed x + mixed y := by
  intro add
  exact noContext (mixedAdditive mixed add (fun x =>
    (covariance x).1.trans (covariance x).2.symm))

end Seeker.Mixed231
