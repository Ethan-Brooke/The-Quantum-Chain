/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_ratios_of_two_rings_numbers_are_blind_to_a_common_knock_and_scale_are_exactly_the_gaussian_rationals_and_every_complex_number_is_a_limit_of_them
title: The ratios of two rings' numbers are blind to a common knock and a common scale, are exactly the Gaussian
 rationals, and every complex number is a limit of them
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:09: "lets keep pushing here and derive the rest of this - lets get to
 complex numbers from the inputs". Used, from the master: the parts of a tally's number and a knocked tally's
 number is i times its number (statements 1 and 8 of the ends for any number of held rings); oriented
 multiplicity (omult) as the builder typed it.
status: PROVED (standard axioms). Nothing is derived from the inputs beyond what is stated. Revised 2026-12-12 11:40
 (MSG builder 337): an unused push_cast at line 68 removed; the old bytes (020fe89e…) are in Old/.
statement: in words. A tally on two rings has two numbers, one Gaussian number for each ring; the ratio is ring
 1's over ring 0's.
 1. A ring's number, as a complex number, by its tally's counts of the four ways.
 2. Its size is twice the sum of the squares of the ring's two oriented multiplicities.
 3. A knocked tally's numbers are i times the tally's.
 4. The ratio is blind to the common knock.
 5. The ratio is blind to a common whole scale: a tally drawn m times over, m not nought, has the same ratio.
 6. The ratio is read by readings blind to a common phase: ring 0's conjugate times ring 1's number, over ring 0's
    size.
 7. The ratio of every tally is a Gaussian rational (a ratio over nought is nought, as Lean divides), and every
    Gaussian rational is the ratio of a tally whose ring 0 number is not nought.
 8. The Gaussian rationals are dense among the complex numbers.
 9. So every complex number is a limit of ratios of tallies on two rings.
 10. (The complex numbers from tallies.) Statements 4, 5, 6, 7 and 9 together.
note: What it shows. The Gaussian integers are the numbers of a ring's tallies (Closet bd23d78: oriented
 multiplicity with the knock). The ratios of two rings' numbers are what a common knock and a common scale leave
 unchanged, and they are fixed by readings blind to a common phase; they are exactly the Gaussian rationals; and
 the complex numbers are their closure, near and far measured by the size of statement 2, the norm the records'
 table gives (Closet f98e77c). J3 is not used: the ratios are dense without it. J3 is what brings the occupant's
 runs near every phase. It does not show: that the occupant reads ratios (that records are blind to a common phase
 is record 153's; blind to a common scale is not ruled); that a limit of readings is itself read (taking the
 closure is the one step that is not a reading: a context's capacity is finite, B04, so what is read is a ratio,
 and the complex numbers are the closure of what can be read); that the carrier, record 165, leaves. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheComplexNumbersFromTalliesARingsNumberAsAComplexNumberAndTheRatioOfTheTwoRingsNumbersOfATallyOnTwoRings
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace APFSib.ComplexFromTallies

open APFOccupant.AnyRings APFOriented Complex

variable {n : ℕ}

/-- 1. A ring's number, as a complex number, by its tally's counts of the four ways. -/
theorem numC_parts (t : WayN n → ℤ) (k : Fin n) :
    numC t k = ((t (k, false, false) + t (k, false, true) - t (k, true, false) - t (k, true, true) : ℤ) : ℂ) +
      ((t (k, false, false) - t (k, false, true) + t (k, true, false) - t (k, true, true) : ℤ) : ℂ) * I := by
  obtain ⟨h1, h2⟩ := numN_parts t k
  rw [numC, GaussianInt.toComplex_def, h1, h2]

/-- 2. A ring's size is twice the sum of the squares of its two oriented multiplicities. -/
theorem the_size_of_a_rings_number_is_twice_the_squares_of_its_oriented_multiplicities (t : WayN n → ℤ)
    (k : Fin n) :
    Complex.normSq (numC t k) =
      2 * ((omult oppN t (k, false, false) : ℝ) ^ 2 + (omult oppN t (k, true, false) : ℝ) ^ 2) := by
  rw [numC_parts, Complex.normSq_apply]
  simp [omult, oppN]
  ring

/-- 3. A knocked tally's numbers are `i` times the tally's. -/
theorem numC_knocked (t : WayN n → ℤ) (k : Fin n) : numC (knockedN t) k = I * numC t k := by
  rw [numC, numC, a_knocked_tallys_number_is_i_times, map_mul]
  congr 1
  rw [GaussianInt.toComplex_def']
  simp

/-- 4. The ratio is blind to the common knock. -/
theorem the_ratio_is_blind_to_the_common_knock (t : WayN 2 → ℤ) : ratio (knockedN t) = ratio t := by
  rw [ratio, ratio, numC_knocked, numC_knocked, mul_div_mul_left _ _ I_ne_zero]

/-- A tally drawn `m` times over has `m` times the numbers. -/
theorem numC_smul (m : ℤ) (t : WayN n → ℤ) (k : Fin n) : numC (m • t) k = (m : ℂ) * numC t k := by
  rw [numC_parts, numC_parts]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- 5. The ratio is blind to a common whole scale. -/
theorem the_ratio_is_blind_to_a_common_scale (m : ℤ) (hm : m ≠ 0) (t : WayN 2 → ℤ) :
    ratio (m • t) = ratio t := by
  rw [ratio, ratio, numC_smul, numC_smul, mul_div_mul_left _ _ (by exact_mod_cast hm)]

/-- 6. The ratio is read by readings blind to a common phase: ring 0's conjugate times ring 1's number, over ring
0's size. -/
theorem the_ratio_is_the_cross_term_over_the_size (t : WayN 2 → ℤ) :
    ratio t = starRingEnd ℂ (numC t 0) * numC t 1 / (Complex.normSq (numC t 0) : ℂ) := by
  rw [ratio]
  by_cases h : numC t 0 = 0
  · rw [h]; simp
  · rw [← Complex.mul_conj, mul_comm (numC t 0), mul_div_mul_left _ _ ((map_ne_zero _).mpr h)]

/-- 7a. The ratio of every tally is a Gaussian rational. -/
theorem every_ratio_is_a_gaussian_rational (t : WayN 2 → ℤ) : ∃ a b : ℚ, ratio t = (a : ℂ) + (b : ℂ) * I := by
  set z0 := numN t 0
  set z1 := numN t 1
  set w := star z0 * z1
  set N : ℤ := z0.re * z0.re + z0.im * z0.im
  refine ⟨(w.re : ℚ) / N, (w.im : ℚ) / N, ?_⟩
  have hw : starRingEnd ℂ (numC t 0) * numC t 1 = (w.re : ℂ) + (w.im : ℂ) * I := by
    rw [numC, numC, ← GaussianInt.toComplex_star, ← map_mul, GaussianInt.toComplex_def]
  have hN : (Complex.normSq (numC t 0) : ℂ) = (N : ℂ) := by
    rw [numC, Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    simp only [N, z0]
    push_cast; ring
  rw [the_ratio_is_the_cross_term_over_the_size, hw, hN]
  push_cast
  rw [add_div, mul_div_right_comm]

/-- 7b. Every Gaussian rational is the ratio of a tally whose ring 0 number is not nought. -/
theorem every_gaussian_rational_is_a_ratio (a b : ℚ) :
    ∃ t : WayN 2 → ℤ, numC t 0 ≠ 0 ∧ ratio t = (a : ℂ) + (b : ℂ) * I := by
  let d : ℤ := (a.den : ℤ) * (b.den : ℤ)
  let p : ℤ := a.num * (b.den : ℤ)
  let q : ℤ := b.num * (a.den : ℤ)
  let t : WayN 2 → ℤ := fun v =>
    if v = (0, false, false) then d else if v = (1, false, false) then p else if v = (1, true, false) then q else 0
  have hd : (d : ℂ) ≠ 0 := by
    have : d ≠ 0 := mul_ne_zero (by exact_mod_cast a.den_nz) (by exact_mod_cast b.den_nz)
    exact_mod_cast this
  have h0 : numC t 0 = (1 + I) * (d : ℂ) := by
    rw [numC_parts]; simp [t]; ring
  have h1 : numC t 1 = (1 + I) * ((p : ℂ) + (q : ℂ) * I) := by
    rw [numC_parts]; simp [t]; ring_nf; linear_combination (-(q : ℂ)) * Complex.I_sq
  have h1I : (1 + I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  refine ⟨t, ?_, ?_⟩
  · rw [h0]; exact mul_ne_zero h1I hd
  · rw [ratio, h0, h1, mul_div_mul_left _ _ h1I]
    have ha : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := by
      rw [← Rat.num_div_den a]; push_cast; rw [Rat.num_div_den]
    have hb : (b : ℂ) = (b.num : ℂ) / (b.den : ℂ) := by
      rw [← Rat.num_div_den b]; push_cast; rw [Rat.num_div_den]
    have hA : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_nz
    have hB : (b.den : ℂ) ≠ 0 := by exact_mod_cast b.den_nz
    rw [ha, hb]
    simp only [d, p, q]
    push_cast
    field_simp

/-- 8. The Gaussian rationals are dense among the complex numbers. -/
theorem the_gaussian_rationals_are_dense :
    DenseRange (fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * I) := by
  have h := (Rat.denseRange_cast.prodMap Rat.denseRange_cast : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)))
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h
    Complex.equivRealProdCLM.symm.continuous
  convert h2 using 1
  funext q
  simp [Complex.equivRealProdCLM_symm_apply]

/-- 9. Every complex number is a limit of ratios of tallies on two rings. -/
theorem every_complex_number_is_a_limit_of_ratios_of_tallies (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : WayN 2 → ℤ, numC t 0 ≠ 0 ∧ dist z (ratio t) < ε := by
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp the_gaussian_rationals_are_dense z ε hε
  obtain ⟨t, ht0, ht⟩ := every_gaussian_rational_is_a_ratio q.1 q.2
  exact ⟨t, ht0, by rw [ht]; exact hq⟩

/-- 10. **The complex numbers from tallies.** -/
theorem the_complex_numbers_from_tallies :
    (∀ t : WayN 2 → ℤ, ratio (knockedN t) = ratio t) ∧
    (∀ (m : ℤ), m ≠ 0 → ∀ t : WayN 2 → ℤ, ratio (m • t) = ratio t) ∧
    (∀ t : WayN 2 → ℤ, ratio t = starRingEnd ℂ (numC t 0) * numC t 1 / (Complex.normSq (numC t 0) : ℂ)) ∧
    (∀ t : WayN 2 → ℤ, ∃ a b : ℚ, ratio t = (a : ℂ) + (b : ℂ) * I) ∧
    (∀ a b : ℚ, ∃ t : WayN 2 → ℤ, numC t 0 ≠ 0 ∧ ratio t = (a : ℂ) + (b : ℂ) * I) ∧
    (∀ z : ℂ, ∀ ε : ℝ, 0 < ε → ∃ t : WayN 2 → ℤ, numC t 0 ≠ 0 ∧ dist z (ratio t) < ε) :=
  ⟨the_ratio_is_blind_to_the_common_knock, the_ratio_is_blind_to_a_common_scale,
    the_ratio_is_the_cross_term_over_the_size, every_ratio_is_a_gaussian_rational,
    every_gaussian_rational_is_a_ratio, every_complex_number_is_a_limit_of_ratios_of_tallies⟩

end APFSib.ComplexFromTallies
