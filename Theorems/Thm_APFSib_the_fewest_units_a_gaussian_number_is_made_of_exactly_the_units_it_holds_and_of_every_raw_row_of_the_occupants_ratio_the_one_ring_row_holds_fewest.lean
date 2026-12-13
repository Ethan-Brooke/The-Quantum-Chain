/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_fewest_units_a_gaussian_number_is_made_of_exactly_the_units_it_holds_and_of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest
title: The fewest units: a Gaussian number is made of exactly the units it holds, and of every raw row of the
 occupant's ratio the one-ring row holds fewest
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 13:37: "B - but we need to rest of it figure out" (call 1 (b)); call 2
 (13:18): record 181's common scale reaches any common nonzero Gaussian factor, so A2's least has no common factor
 beyond a unit. This file types that least, said of the raw rows of the occupant's ratio. Used: this packet's
 nineteenth file (scaleNum, onePlusI, unitOfWay) and twenty-first (unitsOfTwo). Basis line: built against master
 9d389c6, BASIS 58; bears on record 181 and A2; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. Write u for the raw units of two modulators' rings.
 9. (a_number_made_of_raw_units_uses_at_least_the_units_it_holds, every_gaussian_is_made_of_the_units_it_holds)
    A Gaussian number made of raw units (1, i, −1, −i) uses at least the units it holds (the size of its real
    part and of its imaginary part, added), and some making uses exactly that many.
 10. (unitsHeld_eq_one_iff, unitsHeld_pos) It holds one unit exactly when it is a unit, and at least one when it
    is not nought.
 11. (a_raw_row_of_the_occupants_ratio_is_a_gaussian_multiple_of_the_raw_units) A raw row whose two headings stand
    in the ratio of the two rings' raw units is one Gaussian number c times u.
 12. (rawUnits_of_a_multiple_of_the_raw_units) c u holds twice the units c holds.
 13. (of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest) So u holds two units, every multiple
    other than nought holds at least two, and exactly the unit multiples (u and its quarter turns) hold two.
note: What it shows. Under call 2 (a), A2's least is the tally with no common factor beyond a unit. Said of the raw
 rows that read the occupant's ratio, that is the one-ring row: it holds two raw units, and the master's "in step"
 row, (1 + i) u, holds four. The count of units is the least number of raw units that add to a number (9). Not by
 this file: that each raw unit costs ε (record 106, said of held ways, with the grid's dictionary of packet 19);
 any bill, native step or whole trial. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneRingAtEveryPointAFieldInStepWithOneRingTheRawUnitsOfAFieldOfMarksAndTheRawUnitsANumberHolds
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneRing

open APFPaper6 APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.InStep

/-! ## The fewest units -/

/-- C.9 Adding one raw unit raises the units held by at most one. -/
theorem unitsHeld_add_unit_le (u z : GaussianInt) (hu : IsUnitG u) : unitsHeld (u + z) ≤ unitsHeld z + 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp only [unitsHeld, Zsqrtd.re_add, Zsqrtd.im_add] <;> omega

/-- C.9 A Gaussian number made of raw units uses at least the units it holds. -/
theorem a_number_made_of_raw_units_uses_at_least_the_units_it_holds (L : List GaussianInt)
    (hL : ∀ u ∈ L, IsUnitG u) : unitsHeld L.sum ≤ L.length := by
  induction L with
  | nil => simp [unitsHeld]
  | cons u L ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 := unitsHeld_add_unit_le u L.sum (hL u (by simp))
    have h2 := ih (fun v hv => hL v (by simp [hv]))
    omega

/-- C.9 Every Gaussian number is made of exactly as many raw units as it holds. -/
theorem every_gaussian_is_made_of_the_units_it_holds :
    ∀ (n : ℕ) (z : GaussianInt), unitsHeld z = n →
      ∃ L : List GaussianInt, (∀ u ∈ L, IsUnitG u) ∧ L.sum = z ∧ L.length = n := by
  intro n
  induction n with
  | zero =>
    intro z hz
    simp only [unitsHeld] at hz
    refine ⟨[], by simp, ?_, rfl⟩
    rw [List.sum_nil, Zsqrtd.ext_iff, Zsqrtd.re_zero, Zsqrtd.im_zero]
    omega
  | succ n ih =>
    intro z hz
    have hu : ∃ u, IsUnitG u ∧ unitsHeld (z - u) = n := by
      simp only [unitsHeld] at hz
      by_cases h1 : 0 < z.re
      · exact ⟨⟨1, 0⟩, Or.inl rfl, by simp only [unitsHeld, Zsqrtd.re_sub, Zsqrtd.im_sub]; omega⟩
      by_cases h2 : z.re < 0
      · exact ⟨⟨-1, 0⟩, Or.inr (Or.inr (Or.inl rfl)), by simp only [unitsHeld, Zsqrtd.re_sub, Zsqrtd.im_sub]; omega⟩
      by_cases h3 : 0 < z.im
      · exact ⟨⟨0, 1⟩, Or.inr (Or.inl rfl), by simp only [unitsHeld, Zsqrtd.re_sub, Zsqrtd.im_sub]; omega⟩
      · exact ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), by simp only [unitsHeld, Zsqrtd.re_sub, Zsqrtd.im_sub]; omega⟩
    obtain ⟨u, hu, hn⟩ := hu
    obtain ⟨L, hL, hs, hl⟩ := ih (z - u) hn
    refine ⟨u :: L, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hu, hL v hv]
    · rw [List.sum_cons, hs]
      ring
    · rw [List.length_cons, hl]

/-- C.10 A Gaussian number holds one unit exactly when it is a unit. -/
theorem unitsHeld_eq_one_iff (c : GaussianInt) : unitsHeld c = 1 ↔ IsUnitG c := by
  constructor
  · intro h
    simp only [unitsHeld] at h
    have : (c.re = 1 ∧ c.im = 0) ∨ (c.re = 0 ∧ c.im = 1) ∨ (c.re = -1 ∧ c.im = 0) ∨ (c.re = 0 ∧ c.im = -1) := by
      omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Zsqrtd.ext_iff.2 ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Zsqrtd.ext_iff.2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext_iff.2 ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext_iff.2 ⟨h1, h2⟩)))
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- C.10 A Gaussian number other than nought holds at least one unit. -/
theorem unitsHeld_pos (c : GaussianInt) (hc : c ≠ 0) : 1 ≤ unitsHeld c := by
  by_contra h
  apply hc
  simp only [unitsHeld] at h
  rw [Zsqrtd.ext_iff, Zsqrtd.re_zero, Zsqrtd.im_zero]
  omega

/-- C.11 The raw unit of a way of a held ring is a Gaussian unit. -/
theorem unitOfWay_isUnit (a b : Bool) : IsUnitG (unitOfWay a b) := by
  cases a <;> cases b <;> simp [IsUnitG, unitOfWay]

/-- C.11 A unit times its conjugate is one. -/
theorem star_mul_self_of_unit (u : GaussianInt) (hu : IsUnitG u) : star u * u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- C.11 Two headings in the ratio of two units are one Gaussian number times the two units. -/
theorem two_headings_in_the_ratio_of_two_units_are_a_multiple_of_them (R : Num4) (u1 u2 : GaussianInt)
    (h1 : IsUnitG u1) (hR : (⟨R.r, R.x⟩ : GaussianInt) * u2 = ⟨R.y, R.z⟩ * u1) :
    R = scaleNum ((⟨R.r, R.x⟩ : GaussianInt) * star u1) ⟨u1.re, u1.im, u2.re, u2.im⟩ := by
  have hs := star_mul_self_of_unit u1 h1
  have e0 : (⟨R.r, R.x⟩ : GaussianInt) = ((⟨R.r, R.x⟩ : GaussianInt) * star u1) * u1 := by
    calc (⟨R.r, R.x⟩ : GaussianInt) = ⟨R.r, R.x⟩ * (star u1 * u1) := by rw [hs, mul_one]
      _ = _ := by ring
  have e1 : (⟨R.y, R.z⟩ : GaussianInt) = ((⟨R.r, R.x⟩ : GaussianInt) * star u1) * u2 := by
    calc (⟨R.y, R.z⟩ : GaussianInt) = ⟨R.y, R.z⟩ * (star u1 * u1) := by rw [hs, mul_one]
      _ = ((⟨R.y, R.z⟩ : GaussianInt) * u1) * star u1 := by ring
      _ = ((⟨R.r, R.x⟩ : GaussianInt) * u2) * star u1 := by rw [← hR]
      _ = _ := by ring
  rw [scaleNum_eq]
  have a0 := congrArg Zsqrtd.re e0
  have b0 := congrArg Zsqrtd.im e0
  have a1 := congrArg Zsqrtd.re e1
  have b1 := congrArg Zsqrtd.im e1
  rw [Zsqrtd.re_mul] at a0 a1
  rw [Zsqrtd.im_mul] at b0 b1
  apply Num4.ext <;> dsimp only at a0 b0 a1 b1 ⊢ <;> linarith

/-- C.11 A raw row whose headings stand in the ratio of the two rings is a Gaussian multiple of their raw units. -/
theorem a_raw_row_of_the_occupants_ratio_is_a_gaussian_multiple_of_the_raw_units
    (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) (R : Num4)
    (hR : (⟨R.r, R.x⟩ : GaussianInt) *
        unitOfWay ((APFMark.Inside.readsCell z2).2 3) ((APFMark.Inside.readsCell z2).2 7) =
      (⟨R.y, R.z⟩ : GaussianInt) *
        unitOfWay ((APFMark.Inside.readsCell z1).2 3) ((APFMark.Inside.readsCell z1).2 7)) :
    ∃ c : GaussianInt, R = scaleNum c (unitsOfTwo z1 z2) :=
  ⟨_, two_headings_in_the_ratio_of_two_units_are_a_multiple_of_them R _ _ (unitOfWay_isUnit _ _) hR⟩

/-- C.12 Turning by a unit keeps the units a Gaussian number holds. -/
theorem unitsHeld_mul_unit (c u : GaussianInt) (hu : IsUnitG u) : unitsHeld (c * u) = unitsHeld c := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp [unitsHeld, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-- C.12 A number of a place scaled by c holds, on each heading, the units of c times that heading. -/
theorem rawUnits_scaleNum (c : GaussianInt) (q : Num4) :
    rawUnits (scaleNum c q) = unitsHeld (c * ⟨q.r, q.x⟩) + unitsHeld (c * ⟨q.y, q.z⟩) := by
  rw [scaleNum_eq]
  simp only [rawUnits, unitsHeld, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring_nf

/-- C.12 A Gaussian multiple of two rings' raw units holds twice the units its factor holds. -/
theorem rawUnits_of_a_multiple_of_the_raw_units (c : GaussianInt)
    (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) :
    rawUnits (scaleNum c (unitsOfTwo z1 z2)) = 2 * unitsHeld c := by
  rw [rawUnits_scaleNum]
  simp only [unitsOfTwo]
  rw [unitsHeld_mul_unit c _ (unitOfWay_isUnit _ _), unitsHeld_mul_unit c _ (unitOfWay_isUnit _ _)]
  ring

/-- C.13 Of every raw row of the occupant's ratio, the one-ring row holds fewest, two; exactly the unit
multiples hold that few. -/
theorem of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest (c : GaussianInt) (hc : c ≠ 0)
    (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) :
    rawUnits (unitsOfTwo z1 z2) = 2 ∧ 2 ≤ rawUnits (scaleNum c (unitsOfTwo z1 z2)) ∧
      (rawUnits (scaleNum c (unitsOfTwo z1 z2)) = 2 ↔ IsUnitG c) := by
  have e1 : unitsOfTwo z1 z2 = scaleNum ⟨1, 0⟩ (unitsOfTwo z1 z2) := by
    rw [scaleNum_eq]; apply Num4.ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, rawUnits_of_a_multiple_of_the_raw_units]; decide
  · rw [rawUnits_of_a_multiple_of_the_raw_units]; have := unitsHeld_pos c hc; omega
  · rw [rawUnits_of_a_multiple_of_the_raw_units, ← unitsHeld_eq_one_iff]; omega

end APFSib.MobiusOccupant.OneRing
