/-
name: APFAuditor_if_a_repeated_unit_result_leaves_its_starting_line_in_both_groupings_the_rule_is_the_product
title: If a repeated unit result leaves its starting line in both groupings, the rule is the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Under a place turned backward the repeated result stays on the starting line.
 2. So if both groupings of one number three times leave that line, the rule is a fixed number times the product, any
    grouping is one and no first to join holds.
 3. On links, P6 supplies this for each of the four unit tallies.
 4. One of the two alone is not enough.
note: P6 is used on links, not at one place. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AResultOffTheStartingLine
import Theorems.Thm_APFAuditor_under_the_opposite_rule_every_sum_of_one_or_two_pairs_hides_the_change_over_behind_a_turn_and_three_do_not
import Definitions.Def_APFAuditor_UnitWaysAsNumbersAndAComparisonUpToATurn

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.Joining Auditor251 Auditor255

open Builder.OneUnitAcross595 APFOccupant.Crossings

theorem reverseOnLine (x c : GaussianInt) : ¬ Off x (star (star x*c)*c) := by
  unfold Off
  apply not_not.mpr
  simp only [star_mul',star_star]; ring

/-- Read only whether each repeated unit result left the initial line.
    No equality of readings, order of joining, or triple comparison is given. -/
theorem fromTwoBits (B : PairLaw) (t : TurnsTheJoint B)
    (x : GaussianInt) (left : Off x (L B x)) (right : Off x (R B x)) :
    (∀ z w, B z w = B 1 1 * (z*w)) ∧
    (∀ z w u, B (B z w) u = B z (B w u)) ∧ NoFirstToJoin B := by
  have f : ∀ z w, B (i*z) w = i * B z w := by
    rcases t.1 with f|f
    · exact f
    · have k : ∀ z, B z x = star z * B 1 x :=
        backward_is_mirrored_multiple (B.flip x) (fun z => f z x)
      unfold L at left
      rw [k (B x x), k x] at left
      exact (reverseOnLine _ _ left).elim
  have g : ∀ z w, B z (i*w) = i * B z w := by
    rcases t.2 with g|g
    · exact g
    · have k : ∀ z, B x z = star z * B x 1 :=
        backward_is_mirrored_multiple (B x) (g x)
      unfold R at right
      rw [k (B x x),k x] at right
      exact (reverseOnLine _ _ right).elim
  have fact : ∀ z w, B z w = B 1 1 * (z*w) := by
    intro z w
    rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun u => f u w) z,
        forward_is_multiple (B 1) (g 1) w]; ring
  have nz : ∃ z w, B z w ≠ 0 := by
    by_contra! allzero
    exact left (by unfold L; rw [allzero]; simp)
  refine ⟨fact,?_,(no_first_to_join_says_it_is_the_product B nz t).2 fact⟩
  intro z w u
  rw [fact (B z w) u,fact z (B w u),fact z w,fact w u]; ring

/-- P6 itself supplies this much on the link domain. Each of the four
    actual raw singleton tallies works, without normalization. -/
theorem across {E : Type*} (cross : E → GaussianInt →+ GaussianInt)
    (carried : E → Tally) (hact : ∀ l z, cross l z = num (carried l) * z)
    (σ : GaussianInt →+* GaussianInt) (l l' : E) (v : Bool × Bool)
    (hl : carried l = unit v.1 v.2) (hl' : carried l' = unit v.1 v.2) :
    Off (way v) (runMap cross σ [(l,true),(l',true)] (way v)) := by
  unfold way
  rw [(one_unit_in_three_positions cross carried hact σ l l' _ hl hl').2.2]
  obtain ⟨r,s⟩ := v
  unfold Off
  rw [num_eq]
  cases r <;> cases s <;> decide

/-- At 1+i even the yes/no test is exact under unit calibration.
    Without calibration it is sufficient and can be stronger than the goal. -/
theorem calibrated (B : PairLaw) (t : TurnsTheJoint B) (cal : B 1 1 = 1) :
    NoFirstToJoin B ↔ Off a (L B a) ∧ Off a (R B a) := by
  constructor
  · intro m
    have nz : ∃ x y, B x y ≠ 0 := ⟨1,1,by rw [cal]; decide⟩
    have h := (no_first_to_join_decides B nz t m).2
    unfold L R
    rw [h (B a a) a,h a (B a a),h a a,cal]
    unfold Off
    decide
  · rintro ⟨h,k⟩
    exact (fromTwoBits B t a h k).2.2

theorem oneBitInsufficient :
    Off a (L forthBack a) ∧ ¬ Off a (R forthBack a) ∧ ¬ NoFirstToJoin forthBack := by
  refine ⟨?_,?_,scanFails.2.2.2.2.2.2⟩ <;> unfold Off <;> decide

end Auditor256
