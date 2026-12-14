/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_the_numbers_carried_by_a_link_have_equal_parity_and_cannot_be_the_gain_between_single_ring_readings
title: An integer way tally has equal coordinate parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Original numN_parts and Paper 24 Supplement v1.5.
statement: Characterizes the full signed way-tally image and excludes its value as the multiplicative gain between singleton readings.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false
namespace Seeker.Paper24Calibration
open APFOccupant.AnyRings

/-- Image of an integer way tally at one specified ring. -/
theorem image {n : ℕ} (k : Fin n) (z : GaussianInt) :
    (∃ t : WayN n → ℤ, numN t k = z) ↔ z.re % 2 = z.im % 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨ha, hb⟩ := numN_parts t k
    omega
  · intro h
    let t : WayN n → ℤ := fun v =>
      if v.2.1 then 0 else if v.2.2 then (z.re - z.im) / 2 else (z.re + z.im) / 2
    refine ⟨t, Zsqrtd.ext ?_ ?_⟩
    · rw [(numN_parts t k).1]
      simp [t]
      omega
    · rw [(numN_parts t k).2]
      simp [t]
      omega

private theorem squareMod (a : ℤ) : (a * a) % 2 = a % 2 := by
  rw [Int.mul_emod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with h | h <;> rw [h] <;> decide

theorem noUnit {n : ℕ} (t : WayN n → ℤ) (k : Fin n) : ¬ IsUnit (numN t k) := by
  intro h
  let z := numN t k
  have hz : z.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).2 h
  have hp : z.re % 2 = z.im % 2 := (image k z).1 ⟨t, rfl⟩
  have norm : z.norm = z.re * z.re + z.im * z.im := by simp [Zsqrtd.norm]
  have heven : z.norm % 2 = 0 := by
    rw [norm, Int.add_emod, squareMod, squareMod, hp]
    omega
  omega

/-- The signed bank coefficient and the selected native knock both fail this raw unit calibration. -/
theorem noQuarterOrMinusOne {n : ℕ} (t : WayN n → ℤ) (k : Fin n) :
    numN t k ≠ (⟨0,1⟩ : GaussianInt) ∧ numN t k ≠ -1 := by
  constructor <;> intro h <;> have hp := (image k _).1 ⟨t,h⟩ <;> revert hp <;> decide

/-- Both output signs have magnitude one on every original singleton reading. -/
theorem oneContextNorm {n : ℕ} (c : CtxN n) (k : Fin n) : (numN (waysN c) k).norm = 2 := by
  rw [Zsqrtd.norm_def, (numN_parts _ _).1, (numN_parts _ _).2]
  cases a : (c k).2 3 <;> cases b : (c k).2 7 <;> simp [waysN,a,b]

theorem multiplierIsUnit {n m : ℕ} (c : CtxN n) (d : CtxN m) (k : Fin n) (j : Fin m)
    (g : GaussianInt) (h : numN (waysN d) j = g * numN (waysN c) k) : IsUnit g := by
  have q := congrArg Zsqrtd.norm h
  rw [Zsqrtd.norm_mul, oneContextNorm, oneContextNorm] at q
  exact (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) g).1 (by omega)

/-- Even allowing any signed integer tally, matching both singleton readings
and using the raw link count as the gain is impossible. -/
theorem originalTallyCannotBeThisGain {n m l : ℕ} (c : CtxN n) (d : CtxN m)
    (k : Fin n) (j : Fin m) (t : WayN l → ℤ) (a : Fin l) :
    numN (waysN d) j ≠ numN t a * numN (waysN c) k :=
  fun h => noUnit t a (multiplierIsUnit c d k j _ h)

end Seeker.Paper24Calibration
