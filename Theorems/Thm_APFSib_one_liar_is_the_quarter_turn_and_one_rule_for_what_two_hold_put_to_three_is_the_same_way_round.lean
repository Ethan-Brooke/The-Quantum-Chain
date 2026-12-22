/-
name: APFSib_one_liar_is_the_quarter_turn_and_one_rule_for_what_two_hold_put_to_three_is_the_same_way_round
title: One liar is the quarter turn, and one rule for what two hold, put to three, is the same way round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. x = -1/x has no whole number for it; among the occupant's numbers i and -i do it, and no other.
 2. Round three, the sayings multiply to one, so no joint of three, held or settled, is all opposite.
 3. A ring of n liars, and a ring of n occupants each against the next, stand exactly when n is even.
 4. If what two hold depends on their two numbers alone, adds, is turned by a turn of either and is not nought, and any two
    of three stand by the rule of two alone, it is a fixed number times the product, entry by entry of pairOf.
 5. Controls: without a third, with a sign between them, with four outputs, or if a third may change how two stand,
    the opposite rule stands.
note: The author, 16:48: "the liars paradox must be captured". Three at one place, and that a third changes nothing, are premises. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree

set_option autoImplicit false

namespace APFSib.Liar

section Ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **1. One liar has no plain value.** `x = -1/x`, written without division: no whole number does it. -/
theorem one_liar_has_no_plain_value : ¬ ∃ x : ℤ, x * x = -1 := by
  rintro ⟨x, h⟩; nlinarith [mul_self_nonneg x]

/-- **2. One liar is held by the quarter turn.** Among the occupant's numbers, `i` and `-i` do it, and no other. -/
theorem one_liar_is_the_quarter_turn (x : GaussianInt) : x * x = -1 ↔ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  constructor
  · intro h
    have hr := congrArg Zsqrtd.re h
    have hi := congrArg Zsqrtd.im h
    simp at hr hi
    have hxy : x.re * x.im = 0 := by linarith
    rcases mul_eq_zero.mp hxy with e | e
    · rw [e] at hr
      have : (x.im - 1) * (x.im + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with f | f
      · left; ext <;> simp [e]; linarith
      · right; ext <;> simp [e]; linarith
    · rw [e] at hr; nlinarith [mul_self_nonneg x.re]
  · rintro (rfl | rfl) <;> ext <;> simp

/-- **3. Between two, the saying is plainly true or false.** Said twice it is `1`, so it is never imaginary. -/
theorem between_two_it_is_true_or_false (A B : Module.End ℝ V) (hA : A * A = -1) (hB : B * B = -1)
    (c : A * B = B * A) : tells A B * tells A B = 1 := by
  have : A * B * (A * B) = 1 := by
    calc A * B * (A * B) = A * (B * A) * B := by noncomm_ring
      _ = A * (A * B) * B := by rw [c]
      _ = (A * A) * (B * B) := by noncomm_ring
      _ = 1 := by rw [hA, hB]; noncomm_ring
  simp [tells, this]

/-- **4. Round three, the sayings multiply to `1`.** This is an identity on the whole joint. It holds of every
held state, settled or not, so an even number of the three pairs are opposite. -/
theorem round_three (A B C : Module.End ℝ V) (hA : A * A = -1) (hB : B * B = -1) (hC : C * C = -1) :
    tells A B * tells B C * tells C A = 1 := by
  have : A * B * (B * C) * (C * A) = -1 := by
    calc A * B * (B * C) * (C * A) = A * (B * B) * (C * C) * A := by noncomm_ring
      _ = A * A := by rw [hB, hC]; noncomm_ring
      _ = -1 := hA
  simp [tells, this]

/-- **5. No joint of three, held or settled, is all opposite.** -/
theorem no_held_state_is_three_liars (A B C : Module.End ℝ V) (hA : A * A = -1) (hB : B * B = -1)
    (hC : C * C = -1) (v : V) (ab : tells A B v = -v) (bc : tells B C v = -v) (ca : tells C A v = -v) : v = 0 := by
  have h := congrArg (fun f : Module.End ℝ V => f v) (round_three A B C hA hB hC)
  simp only [Module.End.mul_apply, Module.End.one_apply] at h
  rw [ca, map_neg, bc, neg_neg, ab] at h
  have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end Ring

/-- **6. A ring of n liars can be called exactly when n is even.** -/
theorem ring_of_liars (n : ℕ) : (∃ a : ℕ → Bool, (∀ k, a (k + 1) = !a k) ∧ a n = a 0) ↔ Even n := by
  constructor
  · rintro ⟨a, h, hn⟩
    have key : ∀ k, a k = if Even k then a 0 else !a 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [h k, ih]; by_cases e : Even k <;> simp [e, Nat.even_add_one]
    by_contra e
    have := key n
    rw [hn, if_neg e] at this
    cases h0 : a 0 <;> simp [h0] at this
  · intro e
    refine ⟨fun k => decide (Even k), fun k => ?_, by simp [e]⟩
    by_cases h : Even k <;> simp [h, Nat.even_add_one]

/-- **7. A ring of n occupants, each turning the joint against the next, stands exactly when n is even.** -/
theorem ring_of_turns (n : ℕ) :
    (∃ t : ℕ → GaussianInt, (∀ k, t k * t k = -1) ∧ (∀ k, t (k + 1) = -t k) ∧ t n = t 0) ↔ Even n := by
  constructor
  · rintro ⟨t, sq, h, hn⟩
    have key : ∀ k, t k = (-1) ^ k * t 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [h k, ih, pow_succ]; ring
    by_contra e
    have o : Odd n := Nat.not_even_iff_odd.mp e
    have := key n
    rw [hn, o.neg_one_pow] at this
    have z : t 0 = 0 := by
      have : (2 : GaussianInt) * t 0 = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have := sq 0
    rw [z] at this
    norm_num at this
  · intro e
    refine ⟨fun k => (-1) ^ k * ⟨0, 1⟩, fun k => ?_, fun k => ?_, by simp [e.neg_one_pow]⟩
    · have i2 : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
      have p2 : ((-1 : GaussianInt) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      calc (-1 : GaussianInt) ^ k * ⟨0, 1⟩ * ((-1) ^ k * ⟨0, 1⟩)
          = ((-1 : GaussianInt) ^ k * (-1) ^ k) * (⟨0, 1⟩ * ⟨0, 1⟩) := by ring
        _ = -1 := by rw [i2, p2]; ring
    · simp only [pow_succ]; ring

/-- **8. They are one ring.** -/
theorem the_same_ring (n : ℕ) : (∃ a : ℕ → Bool, (∀ k, a (k + 1) = !a k) ∧ a n = a 0) ↔
    ∃ t : ℕ → GaussianInt, (∀ k, t k * t k = -1) ∧ (∀ k, t (k + 1) = -t k) ∧ t n = t 0 :=
  (ring_of_liars n).trans (ring_of_turns n).symm

theorem i_sq : i * i = -1 := by ext <;> simp [i]

/-- An additive map of the occupant's numbers that turns with them is a multiple; turning against them, a mirrored one. -/
theorem forward_is_multiple (f : GaussianInt →+ GaussianInt) (h : ∀ z, f (i * z) = i * f z) (z : GaussianInt) :
    f z = z * f 1 := by
  have e : z = z.re • (1 : GaussianInt) + z.im • (i * 1) := by ext <;> simp [i]
  conv_lhs => rw [e, map_add, map_zsmul, map_zsmul, h]
  ext <;> simp [i]

theorem backward_is_mirrored_multiple (f : GaussianInt →+ GaussianInt) (h : ∀ z, f (i * z) = -(i * f z))
    (z : GaussianInt) : f z = star z * f 1 := by
  have e : z = z.re • (1 : GaussianInt) + z.im • (i * 1) := by ext <;> simp [i]
  conv_lhs => rw [e, map_add, map_zsmul, map_zsmul, h]
  ext <;> simp [i]

section OneRule

variable (B : GaussianInt →+ GaussianInt →+ GaussianInt)

/-- **9. The liar decides.** What two hold depends on their two numbers and nothing more (one `B`); it adds; a turn of
either is a turn of it; it is not nought. If any two of three stand by the same rule as two alone, then the
rule is "alike", and what two hold is a fixed number times the product of their numbers. -/
theorem the_liar_decides (nz : ∃ z w, B z w ≠ 0) (t : TurnsTheJoint B) (r : Bool)
    (alone : Stand r fun z w => B z w)
    (first_third : ∀ w, Stand r fun z u => three B z w u)
    (second_third : ∀ z, Stand r fun w u => three B z w u) :
    r = true ∧ ∀ z w, B z w = B 1 1 * (z * w) := by
  have c0 : B 1 1 ≠ 0 := by
    intro c
    obtain ⟨z, w, h⟩ := nz
    apply h
    rcases t with ⟨h1 | h1, h2 | h2⟩
    · rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun z => h1 z w) z,
        forward_is_multiple (B 1) (h2 1) w, c]; ring
    · rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun z => h1 z w) z,
        backward_is_mirrored_multiple (B 1) (h2 1) w, c]; ring
    · rw [show B z w = star z * B 1 w from backward_is_mirrored_multiple (B.flip w) (fun z => h1 z w) z,
        forward_is_multiple (B 1) (h2 1) w, c]; ring
    · rw [show B z w = star z * B 1 w from backward_is_mirrored_multiple (B.flip w) (fun z => h1 z w) z,
        backward_is_mirrored_multiple (B 1) (h2 1) w, c]; ring
  have i0 : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this
  have half : ∀ x : GaussianInt, x = -x → x = 0 := fun x h => by
    have : (2 : GaussianInt) * x = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have a1 := alone
  have f1 := first_third 1
  have s1 := second_third 1
  have T0 : three B 1 1 1 ≠ 0 := by
    have hc : ∀ x, x ≠ 0 → B x 1 ≠ 0 := by
      intro x hx
      rcases t.1 with h1 | h1
      · rw [show B x 1 = x * B 1 1 from forward_is_multiple (B.flip 1) (fun z => h1 z 1) x]
        exact mul_ne_zero hx c0
      · rw [show B x 1 = star x * B 1 1 from backward_is_mirrored_multiple (B.flip 1) (fun z => h1 z 1) x]
        exact mul_ne_zero (star_ne_zero.mpr hx) c0
    exact hc _ c0
  rcases t with ⟨h1 | h1, h2 | h2⟩
  · refine ⟨?_, fun z w => ?_⟩
    · cases r with
      | true => rfl
      | false =>
        have := a1 1 1
        simp only [h1, h2] at this
        exact absurd (half _ this) (mul_ne_zero i0 c0)
    · rw [show B z w = z * B 1 w from forward_is_multiple (B.flip w) (fun z => h1 z w) z,
        forward_is_multiple (B 1) (h2 1) w]; ring
  · exfalso
    cases r with
    | true =>
      have := a1 1 1
      simp only [h1, h2] at this
      exact absurd (half _ this) (mul_ne_zero i0 c0)
    | false =>
      have := s1 1 1
      simp only [three, h1, h2, map_neg, AddMonoidHom.neg_apply, neg_neg] at this
      exact absurd (half _ this.symm) (by simpa [three] using mul_ne_zero i0 T0)
  · exfalso
    cases r with
    | true =>
      have := a1 1 1
      simp only [h1, h2] at this
      exact absurd (half _ this.symm) (mul_ne_zero i0 c0)
    | false =>
      have := f1 1 1
      simp only [three, h1, h2, map_neg, AddMonoidHom.neg_apply, neg_neg] at this
      exact absurd (half _ this) (by simpa [three] using mul_ne_zero i0 T0)
  · exfalso
    cases r with
    | true =>
      have := f1 1 1
      simp only [three, h1, h2, map_neg, AddMonoidHom.neg_apply, neg_neg] at this
      exact absurd (half _ this) (by simpa [three] using mul_ne_zero i0 T0)
    | false =>
      have := a1 1 1
      simp only [h1, h2, neg_neg] at this
      exact absurd (half _ this.symm) (mul_ne_zero i0 c0)

/-- **10. The opposite rule denies itself.** "Any two are opposite", put to three, is false of some two of them. -/
theorem the_opposite_rule_denies_itself (nz : ∃ z w, B z w ≠ 0) (t : TurnsTheJoint B)
    (alone : Stand false fun z w => B z w) :
    ¬ ((∀ w, Stand false fun z u => three B z w u) ∧ ∀ z, Stand false fun w u => three B z w u) :=
  fun h => Bool.false_ne_true (the_liar_decides B nz t false alone h.1 h.2).1

end OneRule

theorem forthBack_apply (z w : GaussianInt) : forthBack z w = z * star w := rfl

theorem bothBack_apply (z w : GaussianInt) : bothBack z w = star z * star w := rfl

theorem star_i : star i = -i := by ext <;> simp [i]

/-- **11. Without a third, the opposite rule stands.** -/
theorem two_alone_may_be_opposite :
    forthBack 1 1 ≠ 0 ∧ TurnsTheJoint forthBack ∧ Stand false fun z w => forthBack z w := by
  refine ⟨by simp [forthBack_apply], ⟨Or.inl fun z w => ?_, Or.inr fun z w => ?_⟩, ?_⟩
  · simp only [forthBack_apply]; ring
  · simp only [forthBack_apply, star_mul', star_i]; ring
  · intro z w; simp only [forthBack_apply, star_mul', star_i]; ring

/-- **12. Alike when alone is not enough.** If both turn the joint backward, two alone are alike; but when a third joins
by the same rule it is opposite to them both. The third is needed here too. -/
theorem alike_alone_is_not_enough :
    (Stand true fun z w => bothBack z w) ∧ (∀ w, Stand false fun z u => three bothBack z w u) ∧
      ∀ z, Stand false fun w u => three bothBack z w u := by
  refine ⟨fun z w => ?_, fun w z u => ?_, fun z w u => ?_⟩ <;>
    simp only [three, bothBack_apply, star_mul', star_i, star_neg, star_star] <;> ring

/-- **13. If they held something more, opposite could stand among three.** With a sign held between them, so that one
pair may join by one rule and the next by the other, the first two are alike and the third is opposite to both. -/
theorem with_a_sign_between_them_one_may_stand_apart :
    let T := fun z w u : GaussianInt => forthBack (times z w) u
    T 1 1 1 ≠ 0 ∧ (∀ u, Stand true fun z w => T z w u) ∧ (∀ w, Stand false fun z u => T z w u) ∧
      ∀ z, Stand false fun w u => T z w u := by
  have ht : ∀ z w, times z w = z * w := fun _ _ => rfl
  refine ⟨by simp [forthBack_apply, ht], fun u z w => ?_, fun w z u => ?_, fun z w u => ?_⟩ <;>
    simp only [forthBack_apply, ht, star_mul', star_i] <;> ring

/-- **14. If what they hold were not the raw form of an occupant, they could be neither.** Keep both halves, the
product and the mirror, which is four outputs and not two: then two are neither alike nor opposite. -/
theorem with_four_outputs_they_are_neither :
    let R := fun z w : GaussianInt => (z * w, z * star w)
    (¬ ∀ z w, R (i * z) w = R z (i * w)) ∧ ¬ ∀ z w, R (i * z) w = -R z (i * w) := by
  constructor
  · intro h
    have := congrArg (fun p : GaussianInt × GaussianInt => p.2.im) (h 1 1)
    simp [i] at this
  · intro h
    have := congrArg (fun p : GaussianInt × GaussianInt => p.1.im) (h 1 1)
    simp [i] at this

/-- **15. If a third could change how two stand, the opposite rule would stand.** Joined twice by that one rule, the first is
opposite to both of the others, and they are alike. -/
theorem if_a_third_may_change_how_two_stand :
    (Stand false fun z w => forthBack z w) ∧ (∀ w, Stand false fun z u => three forthBack z w u) ∧
      ∀ z, Stand true fun w u => three forthBack z w u := by
  refine ⟨fun z w => ?_, fun w z u => ?_, fun z w u => ?_⟩ <;>
    simp only [three, forthBack_apply, star_mul', star_i] <;> ring

open APFPaper6.TurnRule3 APFPaper6.TwoWays in
/-- **16. The rule the liar leaves is `pairOf`,** corner by corner, up to one fixed number. -/
theorem it_is_pairOf (B : GaussianInt →+ GaussianInt →+ GaussianInt) (nz : ∃ z w, B z w ≠ 0) (t : TurnsTheJoint B)
    (r : Bool) (alone : Stand r fun z w => B z w) (first_third : ∀ w, Stand r fun z u => three B z w u)
    (second_third : ∀ z, Stand r fun w u => three B z w u) (a b : Num4) :
    B (onHeading a) (onHeading b) = B 1 1 * onHeading (pairOf a b).1 ∧
    B (onHeading a) (againstHeading b) = B 1 1 * againstHeading (pairOf a b).1 ∧
    B (againstHeading a) (onHeading b) = B 1 1 * onHeading (pairOf a b).2 ∧
    B (againstHeading a) (againstHeading b) = B 1 1 * againstHeading (pairOf a b).2 := by
  have h := (the_liar_decides B nz t r alone first_third second_third).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> congr 1 <;>
    ext <;> simp [onHeading, againstHeading, pairOf, cmul] <;> ring

end APFSib.Liar
