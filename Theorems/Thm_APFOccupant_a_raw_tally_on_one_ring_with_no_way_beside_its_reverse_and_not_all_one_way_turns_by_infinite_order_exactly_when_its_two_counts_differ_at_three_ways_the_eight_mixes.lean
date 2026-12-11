/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_a_raw_tally_on_one_ring_with_no_way_beside_its_reverse_and_not_all_one_way_turns_by_infinite_order_exactly_when_its_two_counts_differ_at_three_ways_the_eight_mixes
title: A raw tally on one ring, with no way beside its reverse and not all one way, turns by infinite order exactly
 when its two counts differ; at three ways, the eight mixes
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Asked of the builder by Sib, MSG 280 §5 (2026-12-09 11:58 Pacific): "Type the general fact as
 a theorem ... On one ring, a tally with no way beside its reverse, and not all one way, has a turn of infinite order
 exactly when its two counts differ. At three ways, these are the eight mixes." The two conditions are Sib's reading
 of the author's lead to her seat, 11:52 ("this is the raw form of the occupant vs the realized form ... there is no
 such thing as reverse"); her enumeration and her argument are hers. THE LEAD IS NOT A RULING: here R1 and R2 are
 hypotheses. Imported: row 533 (a mix by its counts; the working mix); Mathlib's unique factorization (one lemma).
status: PROVED, on the named hypotheses.
statement: in words. On one ring, a tally has counts not below zero on the ring's four ways. (R1) No way beside its
 reverse: for every way, it or its reverse has count zero. (R2) Spread: two different ways have positive counts.
 1. Where a turn is a number against its mirror (call 29's hturn), the turn comes back after n steps exactly when
    the number does against its mirror after n steps.
 2. A whole Gaussian number comes back against its mirror after some number of steps exactly when it lies on an axis
    or a diagonal: by unique factorization, the number and its mirror then divide each other.
 3. Under R1 and R2, a tally's number comes back after no number of steps exactly when its two positive counts
    differ.
 4. At three ways, R1 and R2 together are exactly the working mix: two of one way and one of the way a knock from it.
 5. At three ways, under R1 and R2, the number comes back after no number of steps.
note: What it shows. Sib's general fact, typed: with no reverse and spread, the turn is of infinite order exactly
 when the counts differ (3, with 1 for the turn itself). At three ways the two conditions pick out exactly the mix row
 533 shows is the one that works (4), and its turn is of infinite order (5). So, if the author rules that a link's
 tally is raw in this sense, the mix is no longer a choice. WHAT IT DOES NOT SHOW. That any ruling gives R1 or R2:
 that is asked of the Seeker (Sib, MSG 279 and 280). That R1 is consistent with every use of the reverse in the ends.
 That a turn of infinite order makes the turns dense: row 531 gives the circle only for row 525's mix, and the step
 from infinite order to density is not retyped here. Sib's counts for four, five and six ways are not typed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_circles_link_which_three_held_ways_two_of_one_way_and_one_a_knock_from_it_read_norm_ten_and_for_every_other_mix_of_three_a_world_whose_turns_are_not_dense
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option autoImplicit false

namespace APFOccupant.RawTally

open APFOccupant.AnyRings APFOccupant.TheMix ComplexConjugate

/-- **1. A turn comes back exactly when the number does against its mirror.** Where a turn `u` is a number `Z`
against its mirror (call 29's `hturn`, `Z ≠ 0`), `u` comes back after `n` steps exactly when `Z ^ n = Z̄ ^ n`. -/
theorem a_turn_comes_back_exactly_when_its_number_does (Z : GaussianInt) (hZ : Z ≠ 0) (u : Circle)
    (hu : (u : ℂ) * ((star Z : GaussianInt) : ℂ) = ((Z : GaussianInt) : ℂ)) (n : ℕ) :
    u ^ n = 1 ↔ Z ^ n = star Z ^ n := by
  have hc : ((star Z : GaussianInt) : ℂ) ≠ 0 := fun h =>
    hZ (by simpa using congrArg star (GaussianInt.toComplex_injective (h.trans (map_zero _).symm)))
  have hu' : (u : ℂ) = (Z : ℂ) / ((star Z : GaussianInt) : ℂ) := by rw [← hu, mul_div_cancel_right₀ _ hc]
  rw [← Circle.coe_inj, Circle.coe_pow, Circle.coe_one, hu', div_pow, div_eq_one_iff_eq (pow_ne_zero _ hc),
    ← map_pow, ← map_pow]
  exact GaussianInt.toComplex_injective.eq_iff

/-- **2. A whole Gaussian number comes back against its mirror after some steps exactly when it lies on an axis or a
diagonal.** By unique factorization: `z ^ n = z̄ ^ n` makes `z` and `z̄` divide each other, so `z̄` is `z` times one of
`1, -1, i, -i`. -/
theorem comes_back_exactly_on_the_axes_and_diagonals (z : GaussianInt) :
    (∃ n : ℕ, 0 < n ∧ z ^ n = star z ^ n) ↔ (z.re = 0 ∨ z.im = 0 ∨ z.re = z.im ∨ z.re = -z.im) := by
  constructor
  · rintro ⟨n, hn, h⟩
    by_cases hz : z = 0
    · left; rw [hz]; rfl
    have hn0 : n ≠ 0 := hn.ne'
    have d1 : z ∣ star z := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn0).1 (h ▸ dvd_refl _)
    have d2 : star z ∣ z := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn0).1 (h ▸ dvd_refl _)
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd d1 d2
    have hnorm : (u : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit
    rw [Zsqrtd.norm_def] at hnorm
    have hre : (u : GaussianInt).re * (u : GaussianInt).re + (u : GaussianInt).im * (u : GaussianInt).im = 1 := by
      linarith
    have h1 : (u : GaussianInt).re ≤ 1 := by nlinarith
    have h2 : -1 ≤ (u : GaussianInt).re := by nlinarith
    have h3 : (u : GaussianInt).im ≤ 1 := by nlinarith
    have h4 : -1 ≤ (u : GaussianInt).im := by nlinarith
    have e1 := congrArg Zsqrtd.re hu
    have e2 := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at e1 e2
    generalize (u : GaussianInt).re = p at *
    generalize (u : GaussianInt).im = q at *
    interval_cases p <;> interval_cases q <;> omega
  · intro h
    refine ⟨4, by norm_num, ?_⟩
    obtain ⟨x, y⟩ := z
    simp only at h
    rcases h with rfl | rfl | rfl | rfl <;>
      · apply Zsqrtd.ext <;>
          simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] <;>
          ring

/-- **3. A raw tally's turn.** On one ring, a tally with counts not below zero, no way beside its reverse (R1), and not
all one way (R2): its number comes back against its mirror after no number of steps exactly when its two counts
differ. -/
theorem a_raw_tally_turns_by_infinite_order_exactly_when_its_two_counts_differ (t : WayN 1 → ℤ)
    (h0 : ∀ v, 0 ≤ t v) (hR1 : ∀ v, t v = 0 ∨ t (oppN v) = 0) (hR2 : ∃ v v', v ≠ v' ∧ 0 < t v ∧ 0 < t v') :
    (∀ n : ℕ, 0 < n → numN t 0 ^ n ≠ star (numN t 0) ^ n) ↔
      (∀ v v', v ≠ v' → 0 < t v → 0 < t v' → t v ≠ t v') := by
  have key : (∀ n : ℕ, 0 < n → numN t 0 ^ n ≠ star (numN t 0) ^ n) ↔
      ¬ ((numN t 0).re = 0 ∨ (numN t 0).im = 0 ∨ (numN t 0).re = (numN t 0).im ∨
        (numN t 0).re = -(numN t 0).im) := by
    rw [← comes_back_exactly_on_the_axes_and_diagonals]
    constructor
    · rintro h ⟨n, hn, e⟩; exact h n hn e
    · intro h n hn e; exact h ⟨n, hn, e⟩
  rw [key, not_iff_comm]
  push Not
  have ha := h0 (0, false, false); have hb := h0 (0, false, true)
  have hc := h0 (0, true, false); have hd := h0 (0, true, true)
  have r1 := hR1 (0, false, false)
  have r2 := hR1 (0, false, true)
  rw [a_mix_by_its_counts t] at r1 r2 hR2 ⊢
  rw [the_number_of_a_mix_by_its_counts]
  clear hR1
  generalize t (0, false, false) = a at *
  generalize t (0, false, true) = b at *
  generalize t (0, true, false) = c at *
  generalize t (0, true, true) = d at *
  simp [oppN] at r1 r2
  rcases r1 with rfl | rfl <;> rcases r2 with rfl | rfl <;>
    simp [Prod.exists, Fin.exists_fin_one, Bool.exists_bool] at hR2 ⊢ <;> omega

/-- **4. At three ways, R1 and R2 are exactly the working mix:** two of one way and one of the way a knock from it. -/
theorem at_three_ways_no_reverse_and_spread_are_the_working_mix (t : WayN 1 → ℤ) (h0 : ∀ v, 0 ≤ t v)
    (h3 : ∑ v, t v = 3) :
    ((∀ v, t v = 0 ∨ t (oppN v) = 0) ∧ (∃ v v', v ≠ v' ∧ 0 < t v ∧ 0 < t v')) ↔
      (∃ v v' : WayN 1, (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) ∧ t v = 2 ∧ t v' = 1) := by
  obtain ⟨ha, hb, hc, hd, hs⟩ := the_counts_of_a_mix t h0 h3
  rw [a_mix_by_its_counts t]
  generalize t (0, false, false) = a at *
  generalize t (0, false, true) = b at *
  generalize t (0, true, false) = c at *
  generalize t (0, true, true) = d at *
  obtain rfl : d = 3 - a - b - c := by omega
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have hc3 : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide

/-- **5. At three ways, a raw tally's turn is of infinite order.** With row 533: a link carrying a raw tally of three
held ways carries the working mix, and its number comes back after no number of steps. -/
theorem at_three_ways_a_raw_tally_turns_by_infinite_order (t : WayN 1 → ℤ) (h0 : ∀ v, 0 ≤ t v)
    (h3 : ∑ v, t v = 3) (hR1 : ∀ v, t v = 0 ∨ t (oppN v) = 0) (hR2 : ∃ v v', v ≠ v' ∧ 0 < t v ∧ 0 < t v') :
    ∀ n : ℕ, 0 < n → numN t 0 ^ n ≠ star (numN t 0) ^ n := by
  rw [a_raw_tally_turns_by_infinite_order_exactly_when_its_two_counts_differ t h0 hR1 hR2]
  obtain ⟨ha, hb, hc, hd, hs⟩ := the_counts_of_a_mix t h0 h3
  have r1 := hR1 (0, false, false)
  have r2 := hR1 (0, false, true)
  intro v v' hvv hv hv' heq
  rw [a_mix_by_its_counts t] at r1 r2 hv hv' heq
  clear hR1 hR2 h3
  generalize t (0, false, false) = a at *
  generalize t (0, false, true) = b at *
  generalize t (0, true, false) = c at *
  generalize t (0, true, true) = d at *
  simp [oppN] at r1 r2
  obtain ⟨k, x, y⟩ := v
  obtain ⟨k', x', y'⟩ := v'
  obtain rfl : k = 0 := Subsingleton.elim _ _
  obtain rfl : k' = 0 := Subsingleton.elim _ _
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp at hvv hv hv' heq <;> omega

end APFOccupant.RawTally
