/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_fold_derived_a_pairing_of_two_gaussian_numbers_on_two_outputs_is_the_product_or_the_mirror_product_and_read_the_same_way_round_it_is_the_product
title: The fold, derived: a pairing of two Gaussian numbers on two outputs is the product or the mirror product, and
 read the same way round it is the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:08 Pacific: "I derive bothi" (read: derive both, the fold and the grid of two
 ways). The fold is the second half of the 20 November 00:55 ruling ("two things at a place hold pairs, sums of
 pairs, and one quarter turn shared"), on which clause 27 rests (Sib 535). Used: call 8 as restated in record 141 (a
 ring, or whatever holds held ways, is read by its two outputs, its number a Gaussian integer); record 200 (the raw
 form has one orientation, the same in every occupant: it reads its two outputs the same way round).
status: PROVED (standard axioms).
statement: in words. A pairing takes the first way's Gaussian number and the second's to a Gaussian number, the
 number of what the two hold together read on two outputs. It adds in each argument. The first way's quarter turn
 acts on it as the carrier's own quarter turn; the second way's acts on it as some map that adds.
 1. An additive map of Gaussian numbers is fixed by what it does to one and to i.
 2. The pairing is the first number times the pairing of one with the second.
 3. The second way's turn sends the pairing of one with one to i times it, or to minus i times it.
 4. So the pairing is a fixed number times the product, or that number times the product with the second number's
    mirror: there is no third way to pair.
 5. (Record 200.) If the second way's turn reads the carrier's two outputs the same way round (the turn of the
    pairing of one with one is ahead of it, by a positive cross term), the pairing is the product, times its value
    at one and one.
 6. Then each way's quarter turn is the one quarter turn of what the two hold: clause 27 on the carrier.
 7. A quarter turn of a carrier that is multiplication by a Gaussian number is i or minus i; read the same way round,
    it is i.
 8. (Control.) The mirror product meets every premise but 5: the second way's turn reads the outputs the other way
    round.
note: What it shows. The 00:55 ruling's "one quarter turn shared" follows from its "pairs, sums of pairs" read on two
 outputs (call 8, record 141) and record 200. Without record 200 there are exactly two joints: the product, and the
 joint with the second way read the other way round. The world's pair (pairOf) is the product, as the theorem file
 beside this one shows. Not shown: that a joint at a pair of headings is read on two outputs. That is call 8 as
 record 141 says it, read of the joint. Research row: not an installed count change (record 196). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_CrossingsAsMapsOfTheCalculusAHopsMapARunsMapAndNumberAndTheTurnNamed

set_option autoImplicit false

namespace APFSib.TheFold

open APFOccupant.Crossings

theorem gaussian_by_parts (w : GaussianInt) : w = (w.re : GaussianInt) + (w.im : GaussianInt) * iG := by
  ext <;> simp [iG]

theorem iG_mul_iG : iG * iG = -1 := by
  ext <;> simp [iG]

/-- 1. An additive map of Gaussian numbers is fixed by what it does to one and to i. -/
theorem an_additive_map_is_fixed_by_one_and_i (f : GaussianInt → GaussianInt)
    (hf : ∀ x y, f (x + y) = f x + f y) (w : GaussianInt) :
    f w = w.re • f 1 + w.im • f iG := by
  let F : GaussianInt →+ GaussianInt := AddMonoidHom.mk' f hf
  have hw : w = w.re • (1 : GaussianInt) + w.im • iG := by
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
    exact gaussian_by_parts w
  have h := congrArg F hw
  rw [map_add, map_zsmul, map_zsmul] at h
  exact h

/-- 2. The pairing is the first number times the pairing of one with the second. -/
theorem the_pairing_is_the_first_number_times_its_pairing_with_one (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w)
    (h1 : ∀ z w, β (iG * z) w = iG * β z w) (z w : GaussianInt) :
    β z w = z * β 1 w := by
  rw [an_additive_map_is_fixed_by_one_and_i (fun x => β x w) (fun x y => hadd1 x y w) z]
  have hi : β iG w = iG * β 1 w := by
    have := h1 1 w
    rwa [mul_one] at this
  simp only [hi, zsmul_eq_mul]
  conv_rhs => rw [gaussian_by_parts z]
  ring

/-- 3. The second way's turn sends the pairing of one with one to i times it or to minus i times it. -/
theorem the_second_turn_is_the_carriers_turn_or_its_reverse (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w) (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (h1 : ∀ z w, β (iG * z) w = iG * β z w)
    (T : GaussianInt → GaussianInt) (h2 : ∀ z w, β z (iG * w) = T (β z w)) :
    β 1 iG = iG * β 1 1 ∨ β 1 iG = -(iG * β 1 1) := by
  have hp := the_pairing_is_the_first_number_times_its_pairing_with_one β hadd1 h1
  set c := β 1 1 with hc
  set d := β 1 iG with hd
  have hneg : β 1 (-1) = -c := by
    have h0 : β 1 0 = 0 := by
      have := hadd2 1 0 0
      simp only [add_zero] at this
      linear_combination -this
    have := hadd2 1 1 (-1)
    rw [add_neg_cancel, h0] at this
    linear_combination -this
  have e1 : ∀ x, x * d = T (x * c) := by
    intro x
    have := h2 x 1
    rw [mul_one, hp x iG, hp x 1] at this
    exact this
  have e2 : ∀ x, T (x * d) = -(x * c) := by
    intro x
    have := h2 x iG
    rw [iG_mul_iG, hp x (-1), hneg, hp x iG] at this
    rw [← this]
    ring
  have hdd : d * d = -(c * c) := by
    rw [e1 d, mul_comm d c, e2 c]
  have hprod : (d - iG * c) * (d + iG * c) = 0 := by
    have : (d - iG * c) * (d + iG * c) = d * d - (iG * iG) * (c * c) := by ring
    rw [this, hdd, iG_mul_iG]
    ring
  rcases mul_eq_zero.mp hprod with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- 4. The pairing is a number times the product, or that number times the product with the mirror. -/
theorem the_pairing_is_the_product_or_the_mirror_product (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w) (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (h1 : ∀ z w, β (iG * z) w = iG * β z w)
    (T : GaussianInt → GaussianInt) (h2 : ∀ z w, β z (iG * w) = T (β z w)) :
    (∀ z w, β z w = β 1 1 * (z * w)) ∨ (∀ z w, β z w = β 1 1 * (z * star w)) := by
  have hp := the_pairing_is_the_first_number_times_its_pairing_with_one β hadd1 h1
  have h1w : ∀ w, β 1 w = w.re • β 1 1 + w.im • β 1 iG :=
    an_additive_map_is_fixed_by_one_and_i (fun x => β 1 x) (fun x y => hadd2 1 x y)
  rcases the_second_turn_is_the_carriers_turn_or_its_reverse β hadd1 hadd2 h1 T h2 with hd | hd
  · left
    intro z w
    rw [hp z w, h1w w, hd, zsmul_eq_mul, zsmul_eq_mul]
    conv_rhs => rw [gaussian_by_parts w]
    ring
  · right
    intro z w
    rw [hp z w, h1w w, hd, zsmul_eq_mul, zsmul_eq_mul]
    have hs : star w = (w.re : GaussianInt) - (w.im : GaussianInt) * iG := by
      ext <;> simp [iG]
    rw [hs]
    ring

theorem the_cross_term_of_i_times (c : GaussianInt) : (star c * (iG * c)).im = c.re * c.re + c.im * c.im := by
  simp [iG]

/-- 5. **Record 200.** Read the same way round, the pairing is the product. -/
theorem read_the_same_way_round_the_pairing_is_the_product (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w) (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (h1 : ∀ z w, β (iG * z) w = iG * β z w)
    (T : GaussianInt → GaussianInt) (h2 : ∀ z w, β z (iG * w) = T (β z w))
    (hor : 0 < (star (β 1 1) * T (β 1 1)).im) :
    ∀ z w, β z w = β 1 1 * (z * w) := by
  have hp := the_pairing_is_the_first_number_times_its_pairing_with_one β hadd1 h1
  have hT : T (β 1 1) = β 1 iG := by
    have := h2 1 1
    rw [mul_one] at this
    exact this.symm
  rcases the_second_turn_is_the_carriers_turn_or_its_reverse β hadd1 hadd2 h1 T h2 with hd | hd
  · rcases the_pairing_is_the_product_or_the_mirror_product β hadd1 hadd2 h1 T h2 with hpr | hmi
    · exact hpr
    · intro z w
      have hm := hmi 1 iG
      rw [hd] at hm
      -- i c = c * (1 * conj i) = - i c, so c = 0
      have hc0 : β 1 1 = 0 := by
        have : (2 : GaussianInt) * iG * β 1 1 = 0 := by
          have hs : star iG = -iG := by ext <;> simp [iG]
          rw [one_mul, hs] at hm
          linear_combination hm
        have h2i : (2 : GaussianInt) * iG ≠ 0 := by
          intro h0
          have := congrArg Zsqrtd.im h0
          simp [iG] at this
        exact (mul_eq_zero.mp this).resolve_left h2i
      exfalso
      rw [hT, hd, hc0] at hor
      simp at hor
  · exfalso
    rw [hT, hd] at hor
    have : (star (β 1 1) * -(iG * β 1 1)).im = -((β 1 1).re * (β 1 1).re + (β 1 1).im * (β 1 1).im) := by
      rw [mul_neg]
      exact congrArg Neg.neg (the_cross_term_of_i_times _)
    rw [this] at hor
    nlinarith [mul_self_nonneg (β 1 1).re, mul_self_nonneg (β 1 1).im]

/-- 6. Then each way's quarter turn is the one quarter turn of what the two hold: clause 27 on the carrier. -/
theorem then_each_ways_turn_is_the_one_quarter_turn (β : GaussianInt → GaussianInt → GaussianInt)
    (hadd1 : ∀ x y w, β (x + y) w = β x w + β y w) (hadd2 : ∀ z x y, β z (x + y) = β z x + β z y)
    (h1 : ∀ z w, β (iG * z) w = iG * β z w)
    (T : GaussianInt → GaussianInt) (h2 : ∀ z w, β z (iG * w) = T (β z w))
    (hor : 0 < (star (β 1 1) * T (β 1 1)).im) (z w : GaussianInt) :
    β (iG * z) w = iG * β z w ∧ β z (iG * w) = iG * β z w := by
  have hpr := read_the_same_way_round_the_pairing_is_the_product β hadd1 hadd2 h1 T h2 hor
  refine ⟨h1 z w, ?_⟩
  rw [hpr z (iG * w), hpr z w]
  ring

/-- 7. A carrier's quarter turn that is multiplication by a Gaussian number is i or minus i; read the same way
round, it is i. -/
theorem a_quarter_turn_by_a_gaussian_number_is_i_or_its_reverse_and_read_the_same_way_round_i (u : GaussianInt)
    (hu : u * u = -1) : (u = iG ∨ u = -iG) ∧
      ∀ x : GaussianInt, x ≠ 0 → 0 < (star x * (u * x)).im → u = iG := by
  have hprod : (u - iG) * (u + iG) = 0 := by
    have : (u - iG) * (u + iG) = u * u - iG * iG := by ring
    rw [this, hu, iG_mul_iG]
    ring
  have hor : u = iG ∨ u = -iG := by
    rcases mul_eq_zero.mp hprod with h | h
    · left; linear_combination h
    · right; linear_combination h
  refine ⟨hor, fun x _ hx => ?_⟩
  rcases hor with h | h
  · exact h
  · exfalso
    rw [h] at hx
    have : (star x * (-iG * x)).im = -(x.re * x.re + x.im * x.im) := by
      rw [neg_mul, mul_neg]
      exact congrArg Neg.neg (the_cross_term_of_i_times _)
    rw [this] at hx
    nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]

/-- 8. **Control.** The mirror product meets every premise but the same way round. -/
theorem the_mirror_product_turns_the_outputs_the_other_way_round :
    (∀ z w : GaussianInt, (iG * z) * star w = iG * (z * star w)) ∧
    (∀ z w : GaussianInt, z * star (iG * w) = -iG * (z * star w)) ∧
    (star (1 : GaussianInt) * (-iG * 1)).im < 0 := by
  have hs : star iG = -iG := by ext <;> simp [iG]
  refine ⟨fun z w => by ring, fun z w => ?_, by simp [iG]⟩
  rw [star_mul', hs]
  ring

end APFSib.TheFold
