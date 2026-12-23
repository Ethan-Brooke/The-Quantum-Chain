/-
name: APFSib_on_record_243s_picture_the_place_along_the_strip_is_what_the_two_hold_together_and_once_round_is_the_two_changed_over
title: On record 243's picture, the place along the strip is what the two hold together, and once round is the two changed over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With P6 and a link carrying what the occupant holds: the joint of two turned a and b times is the starting joint turned by
    the pair's place along the strip.
 2. A knock on either is one step along, the same way.
 3. Two that differ, knocked until each stands where the other stood, take four steps in all, once round.
 4. On that walk the same-way number comes back; the opposite number comes back as its mirror, so it cannot be written on
    the strip.
note: The picture is a premise. The strip gives a place and not a value. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AQuarterTurnTakenSomeTimesAsANumberAndARingKnockedThatOften
import Theorems.Thm_APFBuilder_read_on_the_unordered_pairs_a_covariant_reading_of_two_counts_is_the_total_with_the_mirror_it_is_the_difference_and_there_is_no_third
import Theorems.Thm_APFBuilder_with_a_link_that_carries_what_the_one_occupant_holds_the_joint_is_the_product_and_the_pairing_on_file_and_from_the_far_end_the_two_are_opposite
import Definitions.Def_APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap
import Definitions.Def_APFBuilder_TwoOccupantsAtOnePlaceTheOneCarriedAcrossTheOther

set_option autoImplicit false

namespace APFSib.OnTheStrip

open Builder.Fold571 Builder.CarriedAcross596 APFOccupant.AnyRings APFOccupant.Crossings

theorem quarter_add : ∀ a b : Q, quarter a * quarter b = quarter (a + b) := by decide

theorem num_turned {n : ℕ} (a : Q) (t : WayN n → ℤ) (k : Fin n) : numN (turned a t) k = quarter a * numN t k := by
  unfold turned quarter
  induction a.val with
  | zero => simp
  | succ c ih => rw [Function.iterate_succ_apply', num_knocked, ih, pow_succ]; ring

section

variable {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (carried : L → WayN 1 → ℤ)
  (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
  (link : (WayN 1 → ℤ) → Fin 1 → L) (hlink : ∀ S k, numN (carried (link S k)) 0 = numN S k)

include hact hlink in
/-- **Along the strip is what they hold together.** On record 243's picture, the joint of the two, turned `a` and `b` times,
is the starting joint turned by the pair's place along the strip. It is read off the unordered pair. -/
theorem along_is_the_joint (S T : WayN 1 → ℤ) (a b : Q) :
    together cross link (turned a S) (turned b T) 0 0 = quarter (total s(a, b)) * together cross link S T 0 0 := by
  simp only [it_is_the_product cross carried hact link hlink, num_turned, total_mk, ← quarter_add]; ring

include hact hlink in
/-- **Once round.** Both turned twice: each is its own reverse, and what they hold together is the same. -/
theorem once_round (S T : WayN 1 → ℤ) :
    numN (turned 2 S) 0 = -numN S 0 ∧ numN (turned 2 T) 0 = -numN T 0 ∧
      together cross link (turned 2 S) (turned 2 T) 0 0 = together cross link S T 0 0 := by
  have h : quarter 2 = -1 := by decide
  refine ⟨by rw [num_turned, h]; ring, by rw [num_turned, h]; ring, ?_⟩
  simp only [it_is_the_product cross carried hact link hlink, num_turned, h]; ring

end

/-- **Either one's knock is one step along, the same way.** Only up or down across the strip differs: `b - a` goes down by one
for the first and up by one for the second. -/
theorem either_knock_is_one_step_along (a b : Q) :
    total s(a + 1, b) = total s(a, b) + 1 ∧ total s(a, b + 1) = total s(a, b) + 1 ∧
      b - (a + 1) = (b - a) - 1 ∧ (b + 1) - a = (b - a) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [total_mk, total_mk]; ring
  · rw [total_mk, total_mk]; ring
  · ring
  · ring

/-- **Once round to the same point is the two changed over.** Two that differ, knocked `b - a` times on the first and `a - b`
times on the second, take four steps along in all, which is once round. The first then stands where the second stood and the
second where the first stood, so the pair is at the same point of the strip. -/
theorem once_round_changes_them_over (a b : Q) (h : a ≠ b) :
    (b - a).val + (a - b).val = 4 ∧ a + (b - a) = b ∧ b + (a - b) = a ∧ s(a + (b - a), b + (a - b)) = s(a, b) := by
  refine ⟨?_, by ring, by ring, ?_⟩
  · revert a b; decide
  · rw [add_sub_cancel, add_sub_cancel, Sym2.eq_swap]

/-- **On that walk the same-way number comes back, and the opposite number comes back turned to its mirror.** -/
theorem what_comes_back (a b : Q) :
    quarter b * quarter a = quarter a * quarter b ∧
      star (quarter b) * quarter a = star (star (quarter a) * quarter b) := by
  refine ⟨mul_comm _ _, ?_⟩
  rw [star_mul', star_star, mul_comm]

/-- From places 0 and 1 the opposite number leaves as `i` and comes back as `-i`, its own reverse. -/
theorem the_opposite_rule_comes_back_reversed :
    star (quarter 0) * quarter 1 = iG ∧ star (quarter 1) * quarter 0 = -iG := by decide

/-- So the opposite rule cannot be written on the strip. -/
theorem the_opposite_rule_is_not_on_the_strip :
    ¬ ∃ g : Sym2 Q → GaussianInt, ∀ a b : Q, g s(a, b) = star (quarter a) * quarter b := by
  rintro ⟨g, hg⟩
  have h1 := hg 0 1
  have h2 := hg 1 0
  rw [Sym2.eq_swap, h1] at h2
  exact absurd h2 (by decide)

/-- And the same-way rule can. -/
theorem the_same_way_rule_is_on_the_strip :
    ∃ g : Sym2 Q → GaussianInt, ∀ a b : Q, g s(a, b) = quarter a * quarter b :=
  ⟨fun p => quarter (total p), fun a b => (quarter_add a b).symm⟩

/-- An occupant's own strip: one round of re-entry with one side crossed is the quarter turn, twice round the sign, four times
home. -/
theorem its_own_round : quarter 1 = iG ∧ quarter 2 = -1 ∧ quarter 0 = 1 ∧ quarter 1 * quarter 3 = 1 := by decide

end APFSib.OnTheStrip
