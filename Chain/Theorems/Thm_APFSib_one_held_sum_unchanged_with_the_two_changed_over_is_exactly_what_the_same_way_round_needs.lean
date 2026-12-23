/-
name: APFSib_one_held_sum_unchanged_with_the_two_changed_over_is_exactly_what_the_same_way_round_needs
title: One held sum unchanged with the two changed over is exactly what "the same way round" needs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Two ways at rest and one with one of the two a quarter turn on: if that sum is the same with the two changed over, up to
    ring names and a turn of the whole, the two are alike; and if they are alike it is the same.
 2. It is enough that the changing over is a hold of what they hold. Under the opposite rule it is the mirror.
 3. Alike, with one fixed partner that brings some number back at four and not at two: the product, and any grouping is one.
 4. Control: x on one ring and its mirror on another passes every changed-over sum, and is opposite.
note: That the sum is the same is record 244's content where the author gives it (reading A), and is a premise here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ThreeWaysHeldTogetherWithTheFirstOrTheSecondAQuarterTurnOn
import Theorems.Thm_APFSib_if_two_occupants_may_be_put_in_each_others_place_and_what_they_hold_is_fixed_by_their_two_numbers_a_turn_of_either_is_the_same_turn_of_it
import Definitions.Def_APFSib_AnEncounterOfTwoOccupantsTheSameUpToRingNamesAndATurnAndNothingMore

set_option autoImplicit false

namespace APFSib.ChangedOver

open APFSib.Liar APFSib.Joining APFSib.TwoLiars

variable {n : ℕ}

private theorem i0 : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this

theorem SameHeld.symm {x y : Fin n → GaussianInt} (h : SameHeld x y) : SameHeld y x := by
  obtain ⟨π, u, hu, h⟩ := h
  refine ⟨π⁻¹, u ^ 3, by rw [← pow_mul, show 3 * 4 = 4 * 3 from rfl, pow_mul, hu, one_pow], fun k => ?_⟩
  rw [h (π⁻¹ k), show π (π⁻¹ k) = k from π.apply_symm_apply k]
  linear_combination (-(x k)) * hu

theorem forms (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B) :
    (∀ z w k, B z w k = z * w * B 1 1 k) ∨ (∀ z w k, B z w k = z * star w * B 1 1 k) ∨
      (∀ z w k, B z w k = star z * w * B 1 1 k) ∨ ∀ z w k, B z w k = star z * star w * B 1 1 k := by
  rcases t with ⟨h1 | h1, h2 | h2⟩
  · left; intro z w k
    rw [show B z w k = z * B 1 w k from forward_is_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
      show B 1 w k = w * B 1 1 k from forward_is_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring
  · right; left; intro z w k
    rw [show B z w k = z * B 1 w k from forward_is_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
      show B 1 w k = star w * B 1 1 k from
        backward_is_mirrored_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring
  · right; right; left; intro z w k
    rw [show B z w k = star z * B 1 w k from
        backward_is_mirrored_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
      show B 1 w k = w * B 1 1 k from forward_is_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring
  · right; right; right; intro z w k
    rw [show B z w k = star z * B 1 w k from
        backward_is_mirrored_multiple ((ring B k).flip w) (fun z => h1 z w k) z,
      show B 1 w k = star w * B 1 1 k from
        backward_is_mirrored_multiple (ring B k 1) (fun w => h2 1 w k) w]; ring

/-- **1. One held sum is enough.** Two ways at rest and one with one of the two a quarter turn on. If changing the two over
leaves that one sum the same, up to the names of its rings and one turn of the whole, the two are alike everywhere.
`e` may be any number but nought: the unit itself, or a tally such as 1 + i. -/
theorem one_held_sum_is_enough (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (e : GaussianInt) (he : e ≠ 0) (s : SameHeld (firstOn B e) (secondOn B e)) (z w : GaussianInt) :
    B (i * z) w = B z (i * w) := by
  have he' : star e ≠ 0 := star_ne_zero.mpr he
  have z0 : (∀ k, e * star e * B 1 1 k = 0) → ∀ k, B 1 1 k = 0 := fun h k =>
    (mul_eq_zero.mp (h k)).resolve_left (mul_ne_zero he he')
  have sp : star p = 2 - i := by ext <;> simp [p, i]
  have pp : p = 2 + i := by ext <;> simp [p, i]
  rcases forms B t with f | f | f | f
  · funext k; rw [f, f z]; ring
  · have c0 : ∀ k, B 1 1 k = 0 := by
      obtain ⟨π, u, hu, h⟩ := SameHeld.symm s
      refine z0 (mirror_is_not_undone (fun k => e * star e * B 1 1 k) π u hu fun k => ?_)
      have := h k
      simp only [firstOn, secondOn, Pi.add_apply] at this
      rw [f e e k, f (i * e) e k, f e e (π k), f e (i * e) (π k), star_mul', star_i] at this
      rw [sp, pp]; linear_combination this
    funext k; rw [f, f z, c0]; ring
  · have c0 : ∀ k, B 1 1 k = 0 := by
      obtain ⟨π, u, hu, h⟩ := s
      refine z0 (mirror_is_not_undone (fun k => e * star e * B 1 1 k) π u hu fun k => ?_)
      have := h k
      simp only [firstOn, secondOn, Pi.add_apply] at this
      rw [f e e k, f e (i * e) k, f e e (π k), f (i * e) e (π k), star_mul', star_i] at this
      rw [sp, pp]; linear_combination this
    funext k; rw [f, f z, c0]; ring
  · funext k; rw [f, f z, star_mul', star_mul']; ring

/-- **2. And it is needed.** If the two are alike, changing them over leaves everything they hold as it was. So what is left
to show is that one comparison, no more and no less. -/
theorem alike_exactly_when_the_changed_over_sum_is_the_same (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt))
    (t : TurnsHeldRings B) (e : GaussianInt) (he : e ≠ 0) :
    (∀ z w, B (i * z) w = B z (i * w)) ↔ SameHeld (firstOn B e) (secondOn B e) :=
  ⟨fun h => ⟨1, 1, by simp, fun k => by simp [firstOn, secondOn, h e e]⟩, fun s z w => one_held_sum_is_enough B t e he s z w⟩

/-- **3. If the changing over is a hold of what they hold, they are alike.** A hold respects the common knock. -/
theorem if_the_changing_over_is_a_hold (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (X : (Fin n → GaussianInt) → Fin n → GaussianInt) (over : ∀ z w, X (B z w) = B w z)
    (knock : ∀ v, X (fun k => i * v k) = fun k => i * X v k) (z w : GaussianInt) : B (i * z) w = B z (i * w) := by
  have two : ∀ x : GaussianInt, x = -x → x = 0 := fun x h => by
    have : (2 : GaussianInt) * x = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have i0 : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this
  have key : ∀ k, X (fun k => i * B 1 1 k) k = i * B 1 1 k := fun k => by rw [knock, over]
  rcases forms B t with f | f | f | f
  · funext k; rw [f, f z]; ring
  · have c0 : ∀ k, B 1 1 k = 0 := fun k => by
      have a : (fun k => i * B 1 1 k) = B i 1 := by funext k; rw [f i 1]; simp
      have b := key k
      rw [a, over, f 1 i, star_i] at b
      exact (mul_eq_zero.mp (two (i * B 1 1 k) (by linear_combination -b))).resolve_left i0
    funext k; rw [f, f z, c0]; ring
  · have c0 : ∀ k, B 1 1 k = 0 := fun k => by
      have a : (fun k => i * B 1 1 k) = B 1 i := by funext k; rw [f 1 i]; simp
      have b := key k
      rw [a, over, f i 1, star_i] at b
      exact (mul_eq_zero.mp (two (i * B 1 1 k) (by linear_combination -b))).resolve_left i0
    funext k; rw [f, f z, c0]; ring
  · funext k; rw [f, f z, star_mul', star_mul']; ring

/-- **4. Under the opposite rule the changing over is the mirror,** which is no hold. -/
theorem under_the_opposite_rule_it_is_the_mirror (z w : GaussianInt) : forthBack w z = star (forthBack z w) := by
  simp [forthBack_apply, mul_comm]

/-- **5. One cycle settles the hand.** Alike, and one fixed partner that brings some number back at four and not at two:
then what two hold is the product, and any grouping of three is the same. (The cycle is the Auditor's, 255; she
needs one in each place. With the two alike, one is enough.) -/
theorem alike_with_one_cycle_is_the_product (B : GaussianInt →+ GaussianInt →+ GaussianInt) (t : TurnsTheJoint B)
    (alike : ∀ z w, B (i * z) w = B z (i * w)) (w x : GaussianInt)
    (four : B (B (B (B x w) w) w) w = x) (notTwo : B (B x w) w ≠ x) :
    (∀ z w, B z w = B 1 1 * (z * w)) ∧ ∀ z w u, B (B z w) u = B z (B w u) := by
  have nz : ∃ z w, B z w ≠ 0 := by
    by_contra h; push Not at h
    exact notTwo (by rw [h, ← four, h])
  obtain ⟨c, c0, hc, k | k | k | k⟩ := four_rules B nz t
  · exact ⟨fun z w => by rw [k, ← hc]; ring, fun z w u => by simp only [k]; ring⟩
  · exfalso
    have h := alike 1 1
    rw [k, k, star_mul', star_i] at h
    have z : (2 : GaussianInt) * (i * c) = 0 := by simp only [star_one, mul_one, one_mul] at h; linear_combination h
    exact mul_ne_zero two_ne_zero (mul_ne_zero i0 c0) z
  · exfalso
    have h := alike 1 1
    rw [k, k, star_mul', star_i] at h
    have z : (2 : GaussianInt) * (i * c) = 0 := by simp only [star_one, mul_one, one_mul] at h; linear_combination -h
    exact mul_ne_zero two_ne_zero (mul_ne_zero i0 c0) z
  · exfalso
    set d := star w * c with hd
    have step : ∀ y, B y w = star y * d := fun y => by rw [k, hd]; ring
    have twice : ∀ y, B (B y w) w = y * (star d * d) := fun y => by
      rw [step, step]; simp only [star_mul', star_star]; ring
    have x0 : x ≠ 0 := fun h => notTwo (by rw [h]; simp)
    rw [twice, twice] at four
    have r : star d * d = ((d.norm : ℤ) : GaussianInt) := by
      rw [mul_comm]; exact (Zsqrtd.norm_eq_mul_conj d).symm
    rw [r] at four
    have q : ((d.norm : ℤ) : GaussianInt) * (d.norm : ℤ) = 1 := by
      have : x * ((((d.norm : ℤ) : GaussianInt) * (d.norm : ℤ)) - 1) = 0 := by linear_combination four
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left x0)
    have q' : d.norm * d.norm = 1 := by exact_mod_cast q
    have pos : 0 ≤ d.norm := GaussianInt.norm_nonneg d
    have one : d.norm = 1 := by nlinarith
    exact notTwo (by rw [twice, r, one]; simp)

/-- **6. Without "a turn of the whole", opposite stands on two rings.** Hold x on one ring and its mirror on the other. Every
sum is the same with the two changed over, but for the names of the two rings; and the two are not alike. A turn of
either turns one ring forward and the other back. (This is the design of Seeker 339.) -/
theorem without_a_turn_of_the_whole :
    let R := fun z w : GaussianInt => (![z * star w, star z * w] : Fin 2 → GaussianInt)
    (∀ z w, SameHeld (R z w) (R w z)) ∧ SameHeld (R 1 1 + R 1 1 + R i 1) (R 1 1 + R 1 1 + R 1 i) ∧
      ¬ ∀ z w, R (i * z) w = R z (i * w) := by
  refine ⟨fun z w => ⟨Equiv.swap 0 1, 1, by simp, fun k => ?_⟩, ⟨Equiv.swap 0 1, 1, by simp, fun k => ?_⟩, fun h => ?_⟩
  · fin_cases k <;> simp [mul_comm]
  · fin_cases k <;> simp
  · have := congrArg Zsqrtd.im (congrFun (h 1 1) 0)
    simp [i] at this

end APFSib.ChangedOver
