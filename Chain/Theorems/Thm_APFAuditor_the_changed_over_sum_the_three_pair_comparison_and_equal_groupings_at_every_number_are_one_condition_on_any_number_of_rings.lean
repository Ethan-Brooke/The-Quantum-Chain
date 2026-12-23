/-
name: APFAuditor_the_changed_over_sum_the_three_pair_comparison_and_equal_groupings_at_every_number_are_one_condition_on_any_number_of_rings
title: The changed-over sum, the three-pair comparison, and equal groupings at every number are one condition, on any number of rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For a rule that adds and turns with either: Sib's changed-over sum is the same exactly when the three-pair comparison is.
 2. Both hold exactly when the two groupings of a and of b are equal, and exactly when they are at every number.
 3. With one result off the starting line on a ring, any grouping of any three numbers is one there.
note: What is missing is why reassigning the numbers leaves the sum as it was (record 244 gives it as the author's meaning). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheChangedOverSumTheThreePairComparisonAndEqualGroupings
import Theorems.Thm_APFAuditor_if_a_repeated_unit_result_leaves_its_starting_line_in_both_groupings_the_rule_is_the_product
import Theorems.Thm_APFSib_one_held_sum_unchanged_with_the_two_changed_over_is_exactly_what_the_same_way_round_needs
import Definitions.Def_APFAuditor_AResultOffTheStartingLine
import Definitions.Def_APFSib_ThreeWaysHeldTogetherWithTheFirstOrTheSecondAQuarterTurnOn

set_option autoImplicit false

namespace Auditor257

open APFSib.Liar APFSib.Joining APFSib.TwoLiars APFSib.ChangedOver

open Auditor251 Auditor256

variable {n : ℕ} (B : Law n) (t : TurnsHeldRings B)

include t in
theorem twoSums : SibTest B ↔ Distinct B := by
  have j := alike_exactly_when_the_changed_over_sum_is_the_same B t a (by decide)
  constructor
  · intro h
    have eq : B b a = B a b := by rw [tallies.2.2.1]; exact (j.mpr h) a a
    have d : leftSum B = rightSum B := by unfold leftSum rightSum; rw [eq]
    exact ⟨1,1,one_pow _,fun k => by simp [d]⟩
  · intro h
    exact j.mp (exactRepeated B t (.inr h)).1

private theorem atBoth (f : GaussianInt →+ GaussianInt →+ GaussianInt)
    (u : TurnsTheJoint f) (ha : L f a = R f a) (hb : L f b = R f b) :
    ∀ z w, f (i*z) w = f z (i*w) := by
  by_cases live : ∃ z w, f z w ≠ 0
  · have nz : ∀ z w, z ≠ 0 → w ≠ 0 → f z w ≠ 0 := by
      obtain ⟨c,hc,_,h|h|h|h⟩ := four_rules f live u
      all_goals
        intro z w hz hw
        rw [h]
        exact mul_ne_zero (mul_ne_zero (by simp [hz]) (by simp [hw])) hc
    have ha0 : a ≠ 0 := by decide
    have hl : L f a ≠ 0 := nz _ _ (nz _ _ ha0 ha0) ha0
    have hr : R f a ≠ 0 := by rwa [← ha]
    apply sameUnit f u a (mul_ne_zero hl hr)
    unfold Agrees
    rw [← tallies.2.2.1,ha,hb]
  · push Not at live
    intro z w
    rw [live,live]

include t in
theorem exactCriterion : SibTest B ↔ (Repeats B a ∧ Repeats B b) := by
  constructor
  · intro h
    have e := (exactRepeated B t (.inr ((twoSums B t).mp h))).2
    exact ⟨fun k => e k a,fun k => e k b⟩
  · rintro ⟨ha,hb⟩
    apply (alike_exactly_when_the_changed_over_sum_is_the_same B t a (by decide)).mp
    intro z w
    funext k
    exact atBoth (ring B k) (APFSib.Regroup.ring_turns B t k) (ha k) (hb k) z w

include t in
theorem allRepeats : SibTest B ↔ ∀ x, Repeats B x := by
  constructor
  · intro h x k
    exact (exactRepeated B t (.inr ((twoSums B t).mp h))).2 k x
  · exact fun h => (exactCriterion B t).mpr ⟨h a,h b⟩

include t in
theorem oneOffLine (h : SibTest B) (k : Fin n)
    (off : Off a (L (ring B k) a)) :
    NoFirstToJoin (ring B k) ∧
    ∀ x y z, ring B k (ring B k x y) z = ring B k x (ring B k y z) := by
  have r : Off a (R (ring B k) a) := by
    rw [← (allRepeats B t).mp h a k]; exact off
  have e := fromTwoBits (ring B k) (APFSib.Regroup.ring_turns B t k) a off r
  exact ⟨e.2.2,e.2.1⟩

end Auditor257
