/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence
title: The fold from the one rule: a pairing that keeps each way's tick is the product, so the K4 end takes no
 orientation sentence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:37 Pacific: "lets derive its calls", of the K4 end (Sib 540). Sib 539 derived
 the fold with record 200's sentence ("read the same way round"). Here the same is had from the grid of one way: the
 one rule (the relay, MarkWorld.relay) turns a way's two parts u and v to u + i v and u - i v.
status: PROVED (standard axioms).
statement: in words. A pairing takes the first way's Gaussian number and the second's to a Gaussian number of what
 the two hold, and adds in each argument. It keeps the one rule in a way's index when, the way's two parts turned by
 the rule, the pair's two parts are turned by the rule too: a pair stays a pair under each way's tick.
 1. The one rule, in Gaussian numbers: the relay turns a way's parts u, v to u + i v and u - i v.
 2. A pairing that keeps the second way's rule turns with the joint's own i in the second argument.
 3. One that keeps the first way's rule turns with it in the first.
 4. So a pairing that keeps the one rule in each way is the product, times its value at one and one.
 5. (Control.) The mirror pairing does not keep the second way's rule.
 6. The product keeps the one rule in each way.
note: What it shows. The K4 end's statement 6 needs no orientation sentence: the fold follows from the one rule
 acting on the joint in each way's index, which is what the grid of two ways is (Sib 539: on pairs each way's tick is
 the one-way tick of that way's field). So record 200 is not taken by the K4 end. Research row: not an installed
 count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_fold_derived_a_pairing_of_two_gaussian_numbers_on_two_outputs_is_the_product_or_the_mirror_product_and_read_the_same_way_round_it_is_the_product
import Definitions.Def_APFPaper6_MarkAndMaking

set_option autoImplicit false

namespace APFSib.TheFoldFromTheRule

open APFOccupant.Crossings APFSib.TheFold APFPaper6 APFPaper6.TurnRule3

/-- 1. The one rule, in Gaussian numbers. -/
theorem the_one_rule_in_gaussian_numbers (q : Num4) :
    (⟨(MarkWorld.relay q).r, (MarkWorld.relay q).x⟩ : GaussianInt) = ⟨q.r, q.x⟩ + iG * ⟨q.y, q.z⟩ ∧
    (⟨(MarkWorld.relay q).y, (MarkWorld.relay q).z⟩ : GaussianInt) = ⟨q.r, q.x⟩ - iG * ⟨q.y, q.z⟩ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [MarkWorld.relay, iG]; ring

/-- 2. A pairing that keeps the second way's rule turns with the joint's i in the second argument. -/
theorem a_pairing_that_keeps_the_second_ways_rule_turns_with_the_joint (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (hR2 : ∀ z u v, β z (u + iG * v) = β z u + iG * β z v) (z v : GaussianInt) :
    β z (iG * v) = iG * β z v := by
  have h0 : β z 0 = 0 := by
    have := hadd2 z 0 0
    simp only [add_zero] at this
    linear_combination -this
  have := hR2 z 0 v
  rw [zero_add, h0, zero_add] at this
  exact this

/-- 3. A pairing that keeps the first way's rule turns with the joint's i in the first argument. -/
theorem a_pairing_that_keeps_the_first_ways_rule_turns_with_the_joint (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w)
    (hR1 : ∀ u v w, β (u + iG * v) w = β u w + iG * β v w) (v w : GaussianInt) :
    β (iG * v) w = iG * β v w := by
  have h0 : β 0 w = 0 := by
    have := hadd1 0 0 w
    simp only [add_zero] at this
    linear_combination -this
  have := hR1 0 v w
  rw [zero_add, h0, zero_add] at this
  exact this

/-- 4. A pairing that keeps the one rule in each way is the product. -/
theorem a_pairing_that_keeps_the_one_rule_in_each_way_is_the_product
    (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w) (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (hR1 : ∀ u v w, β (u + iG * v) w = β u w + iG * β v w)
    (hR2 : ∀ z u v, β z (u + iG * v) = β z u + iG * β z v) (z w : GaussianInt) :
    β z w = β 1 1 * (z * w) := by
  have h1 := a_pairing_that_keeps_the_first_ways_rule_turns_with_the_joint β hadd1 hR1
  have h2 := a_pairing_that_keeps_the_second_ways_rule_turns_with_the_joint β hadd2 hR2
  have e1 := the_pairing_is_the_first_number_times_its_pairing_with_one β hadd1 h1 z w
  have e2 := the_pairing_is_the_first_number_times_its_pairing_with_one (fun x y => β y x)
    (fun x y w => hadd2 w x y) (fun x y => h2 y x) w 1
  rw [e1, e2]
  ring

/-- 5. **Control.** The mirror pairing does not keep the second way's rule. -/
theorem the_mirror_pairing_does_not_keep_the_second_ways_rule :
    ¬ ∀ z u v : GaussianInt, z * star (u + iG * v) = z * star u + iG * (z * star v) := by
  intro h
  have := congrArg Zsqrtd.im (h 1 0 1)
  simp [iG] at this

/-- 6. The product keeps the one rule in each way. -/
theorem the_product_keeps_the_one_rule_in_each_way :
    (∀ u v w : GaussianInt, (u + iG * v) * w = u * w + iG * (v * w)) ∧
    (∀ z u v : GaussianInt, z * (u + iG * v) = z * u + iG * (z * v)) :=
  ⟨fun _ _ _ => by ring, fun _ _ _ => by ring⟩

end APFSib.TheFoldFromTheRule
