/-
name: APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows
title: "Which joined first is no fact" says as much as the product, and under the opposite rule the first shows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A rule that adds, is not nought and turns with either is one of four, up to a fixed number.
 2. The last to join changes nothing in how the two already there stand.
 3. Given the rest, "which joined first is no fact" holds exactly for a fixed number times the product; on any number of
    held rings, ring by ring.
 4. Under the opposite rule, who joined first shows.
 5. The product on one ring and the mirror on the other is no turn of the whole.
 6. Under B02's potential states, a third can be there.
note: That the order of joining is no fact is world content and stays a premise (Auditor 253). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings
import Theorems.Thm_APFSib_one_liar_is_the_quarter_turn_and_one_rule_for_what_two_hold_put_to_three_is_the_same_way_round
import Definitions.Def_APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace APFSib.Joining

open APFSib.Liar

/-- A rule that adds, is not nought and turns with either of two is one of four, up to a fixed number. -/
theorem four_rules (B : GaussianInt →+ GaussianInt →+ GaussianInt) (nz : ∃ z w, B z w ≠ 0) (t : TurnsTheJoint B) :
    ∃ c : GaussianInt, c ≠ 0 ∧ c = B 1 1 ∧ ((∀ z w, B z w = z * w * c) ∨ (∀ z w, B z w = z * star w * c) ∨
      (∀ z w, B z w = star z * w * c) ∨ ∀ z w, B z w = star z * star w * c) := by
  have key : (∀ z w, B z w = z * w * B 1 1) ∨ (∀ z w, B z w = z * star w * B 1 1) ∨
      (∀ z w, B z w = star z * w * B 1 1) ∨ ∀ z w, B z w = star z * star w * B 1 1 := by
    rcases t with ⟨h1 | h1, h2 | h2⟩
    · left; intro z w
      rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun z => h1 z w) z,
        forward_is_multiple (B 1) (h2 1) w]; ring
    · right; left; intro z w
      rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun z => h1 z w) z,
        backward_is_mirrored_multiple (B 1) (h2 1) w]; ring
    · right; right; left; intro z w
      rw [show B z w = star z * B 1 w from backward_is_mirrored_multiple (B.flip w) (fun z => h1 z w) z,
        forward_is_multiple (B 1) (h2 1) w]; ring
    · right; right; right; intro z w
      rw [show B z w = star z * B 1 w from backward_is_mirrored_multiple (B.flip w) (fun z => h1 z w) z,
        backward_is_mirrored_multiple (B 1) (h2 1) w]; ring
  refine ⟨B 1 1, ?_, rfl, key⟩
  intro c
  obtain ⟨z, w, h⟩ := nz
  rcases key with k | k | k | k <;> exact h (by rw [k, c, mul_zero])

/-- **1. The last to join changes nothing** in how the two already there stand. No premise but the one rule. -/
theorem the_last_to_join_changes_nothing (B : GaussianInt →+ GaussianInt →+ GaussianInt) (r : Bool)
    (h : Stand r fun z w => B z w) :
    (∀ u, Stand r fun z w => three B z w u) ∧ ∀ z, Stand r fun w u => threeR B z w u := by
  cases r with
  | true => exact ⟨fun u z w => congrArg (fun x => B x u) (h z w), fun z w u => congrArg (fun x => B z x) (h w u)⟩
  | false =>
    refine ⟨fun u z w => ?_, fun z w u => ?_⟩
    · show B (B (i * z) w) u = -B (B z (i * w)) u
      rw [show B (i * z) w = -B z (i * w) from h z w, map_neg]; rfl
    · show B z (B (i * w) u) = -B z (B w (i * u))
      rw [show B (i * w) u = -B w (i * u) from h w u, map_neg]

private theorem half {x : GaussianInt} (h : x = -x) : x = 0 := by
  have : (2 : GaussianInt) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

private theorem i0 : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this

/-- **2. If which joined first is no fact, any two are alike,** and what two hold is a fixed number times the product. -/
theorem no_first_to_join_decides (B : GaussianInt →+ GaussianInt →+ GaussianInt) (nz : ∃ z w, B z w ≠ 0)
    (t : TurnsTheJoint B) (h : NoFirstToJoin B) :
    (Stand true fun z w => B z w) ∧ ∀ z w, B z w = B 1 1 * (z * w) := by
  obtain ⟨c, c0, hc, k | k | k | k⟩ := four_rules B nz t
  · refine ⟨fun z w => ?_, fun z w => by rw [k, ← hc]; ring⟩
    show B (i * z) w = B z (i * w)
    rw [k, k]; ring
  · exfalso
    have a : ∀ z, Stand true fun w u => three B z w u := fun z w u => by
      simp only [three, k, star_mul', star_i]; ring
    have b := h.2 true a 1 1 1
    simp only [threeR, k, star_mul', star_i, star_star, star_one, star_neg, mul_one, one_mul] at b
    refine mul_ne_zero (mul_ne_zero i0 (star_ne_zero.mpr c0)) c0 (half ?_)
    linear_combination -b
  · exfalso
    have a : ∀ u, Stand false fun z w => three B z w u := fun u z w => by
      show three B (i * z) w u = -three B z (i * w) u
      simp only [three, k, star_mul', star_i, star_star, star_neg]; ring
    have b := h.1 false a 1 1 1
    simp only [threeR, k, star_mul', star_i, star_star, star_one, star_neg, mul_one, one_mul] at b
    refine mul_ne_zero (mul_ne_zero i0 c0) c0 (half ?_)
    linear_combination -b
  · exfalso
    have a : ∀ z, Stand false fun w u => three B z w u := fun z w u => by
      show three B z (i * w) u = -three B z w (i * u)
      simp only [three, k, star_mul', star_i, star_star, star_neg]; ring
    have b := h.2 false a 1 1 1
    simp only [threeR, k, star_mul', star_i, star_star, star_one, star_neg, mul_one, one_mul] at b
    refine mul_ne_zero (mul_ne_zero i0 (star_ne_zero.mpr c0)) c0 (half ?_)
    linear_combination b

/-- **3. What it costs.** Given the rest, "which joined first is no fact" says as much as "the rule is the product". -/
theorem no_first_to_join_says_it_is_the_product (B : GaussianInt →+ GaussianInt →+ GaussianInt)
    (nz : ∃ z w, B z w ≠ 0) (t : TurnsTheJoint B) :
    NoFirstToJoin B ↔ ∀ z w, B z w = B 1 1 * (z * w) := by
  refine ⟨fun h => (no_first_to_join_decides B nz t h).2, fun k => ?_⟩
  have e : ∀ z w u, three B z w u = threeR B z w u := fun z w u => by
    simp only [three, threeR]; rw [k (B z w) u, k z w, k z (B w u), k w u]; ring
  exact ⟨fun r a u => by simpa only [e] using a u, fun r a z => by simpa only [e] using a z⟩

section Rings

variable {n : ℕ}

theorem ring_apply (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (k : Fin n) (z w : GaussianInt) :
    ring B k z w = B z w k := rfl

/-- **4. On held rings, any number of them.** What two hold may be any number of held rings; each holds a number, and a
number joins by the one rule. If which joined first is no fact, what two hold is the product, times one fixed
number for each ring. Nothing is assumed of how many outputs the joint has. -/
theorem on_any_held_rings (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt))
    (t : TurnsHeldRings B) (h : ∀ k, NoFirstToJoin (ring B k)) (z w : GaussianInt) :
    B (i * z) w = B z (i * w) ∧ ∀ k, B z w k = B 1 1 k * (z * w) := by
  have p : ∀ z w k, B z w k = B 1 1 k * (z * w) := by
    intro z w k
    by_cases e : ∃ z w, ring B k z w ≠ 0
    · exact (no_first_to_join_decides (ring B k) e
        ⟨t.1.imp (fun a z w => a z w k) fun a z w => a z w k, t.2.imp (fun a z w => a z w k) fun a z w => a z w k⟩
        (h k)).2 z w
    · push Not at e
      rw [show B z w k = 0 from e z w, show B 1 1 k = 0 from e 1 1, zero_mul]
  exact ⟨funext fun k => by rw [p, p z]; ring, p z w⟩

end Rings

/-- **5. Under the opposite rule, who joined first shows.** Join the first two first: the last two are alike. Join the last
two first: they are opposite. -/
theorem under_the_opposite_rule_the_first_shows :
    (∀ z, Stand true fun w u => three forthBack z w u) ∧ (∀ z, Stand false fun w u => threeR forthBack z w u) ∧
      ¬ NoFirstToJoin forthBack := by
  refine ⟨if_a_third_may_change_how_two_stand.2.2,
    (the_last_to_join_changes_nothing forthBack false two_alone_may_be_opposite.2.2).2, fun h => ?_⟩
  have := (no_first_to_join_decides forthBack ⟨1, 1, two_alone_may_be_opposite.1⟩ two_alone_may_be_opposite.2.1 h).1 1 1
  have := congrArg Zsqrtd.im this
  simp [forthBack_apply, i] at this

/-- **6. Both halves are two held rings, and no turn of the whole.** Hold the product on one ring and the mirror on the
other: a turn of the second occupant turns one ring forward and the other back. -/
theorem both_halves_are_not_turned_as_one :
    let R := fun (z w : GaussianInt) => (![z * w, z * star w] : Fin 2 → GaussianInt)
    (¬ ∀ z w k, R z (i * w) k = i * R z w k) ∧ ¬ ∀ z w k, R z (i * w) k = -(i * R z w k) := by
  constructor
  · intro h
    have := congrArg Zsqrtd.im (h 1 1 1)
    simp [i] at this
  · intro h
    have := congrArg Zsqrtd.im (h 1 1 0)
    simp [i] at this

/-- **7. A third can be there (B02).** If every combination of sides of every finite family of distinctions is held by
some potential state, then for any point and any three occupants whose marks are distinct distinctions, some
potential state has the marks of all three telling that point. -/
theorem a_third_can_be_there {X D M : Type*} [Fintype M] [DecidableEq D] (reads : D → X → Bool)
    (B02 : ∀ (F : Finset D) (f : D → Bool), ∃ x, ∀ d ∈ F, reads d x = f d)
    (mark : Fin 3 × M → D) (inj : Function.Injective mark) (point : M → Bool) :
    ∃ x, ∀ o m, reads (mark (o, m)) x = point m := by
  classical
  obtain ⟨x, hx⟩ := B02 (Finset.univ.image mark)
    (fun d => if h : ∃ p, mark p = d then point (Classical.choose h).2 else true)
  refine ⟨x, fun o m => ?_⟩
  have e : ∃ p, mark p = mark (o, m) := ⟨_, rfl⟩
  rw [hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), dif_pos e, inj (Classical.choose_spec e)]

end APFSib.Joining
