/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 739; research, record 196)
name: APFOne_the_dictionarys_factor_is_forced_a_factor_reading_the_raw_unit_as_a_family_of_held_rings_and_some_raw_number_as_one_held_ring_is_one_held_rings_number
title: The dictionary's factor is forced: a factor that reads the raw unit as a family of held rings, and some raw
 number as one held ring, is one held ring's number, 1 + i times a unit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 13:44 Pacific: "yes", to try to derive the dictionary (record 197 item
 3, packet 19, row 1339; A18), the one exit (ii) item left to this seat. Used: packet 19 (row 1339: one held ring
 reads 1 + i times its way's raw unit; the scaled number part by part; the calibrated field holds families; a number
 whose headings' parts are each of one parity is calibrated); G′ (PartsPaired: a place holds a family of held rings
 exactly when each heading's parts are of one parity).
status: PROVED for the definitions supplied; research row under record 196. No claim beyond the statement.
statement: (1) Scaling by a product is scaling by each in turn, and scaling by one changes nothing. (2) Each of the
 four numbers one held ring reads (1 + i times a unit) reads every raw number as a family of held rings, and reaches
 every family once. (3) Conversely, a factor that reads the raw unit on one heading as a family of held rings, and
 reads some raw number as one held ring on that heading, is the number of one held ring. (4) So a factor reads
 every raw number as a family and reaches every family exactly when it is the number one held ring reads.
 (5) Any two such factors differ by a unit.
note: What it means. Packet 19's dictionary (a raw unit of the grid's field is one held ring; one ring reads 1 + i
 times a unit) is not a free choice of factor. Given that the grid's field is read as the number of held ways (call
 8 read at the grid, premise one of (3)) and that the grid can carry one held ring (what "in step with one ring",
 record 197 item 1, asks of any factor before one is named, premise two of (3)), the factor is forced up to a unit,
 and record 198 makes a common unit factor unread. Whether this classifies A18 as call 8 read at the grid is the
 Auditor's reading. Not by this file: the tied grid's joint factor; which family a place holds beyond its number
 (record 212 makes families of one number one object). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFSib.MobiusOccupant.RingsAsFields APFSib.MobiusOccupant.Calibration

namespace APFOne.Dictionary

/-- 1. Scaling by a product is scaling by each in turn. -/
theorem scaling_by_a_product_is_scaling_by_each_in_turn (c d : GaussianInt) (q : Num4) :
    scaleNum (c * d) q = scaleNum c (scaleNum d q) := by
  rw [scaleNum_eq, scaleNum_eq, scaleNum_eq]
  apply Num4.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- 1. Scaling by one changes nothing. -/
theorem scaling_by_one_changes_nothing (q : Num4) : scaleNum 1 q = q := by
  rw [scaleNum_eq]
  apply Num4.ext <;> simp

theorem each_unit_has_an_inverse (a b : Bool) : ∃ v : GaussianInt, unitOfWay a b * v = 1 := by
  cases a <;> cases b
  · exact ⟨1, by decide⟩
  · exact ⟨⟨0, 1⟩, by decide⟩
  · exact ⟨⟨0, -1⟩, by decide⟩
  · exact ⟨-1, by decide⟩

/-- 2. Each number one held ring reads, 1 + i times a unit, reads every raw number as a family of held rings and
reaches every family once. -/
theorem one_held_rings_number_reads_every_raw_number_as_a_family_and_reaches_every_family_once (a b : Bool) :
    (∀ q : Num4, APFSib.MobiusOccupant.Bridge.PartsPaired (scaleNum (onePlusI * unitOfWay a b) q)) ∧
      ∀ q : Num4, APFSib.MobiusOccupant.Bridge.PartsPaired q →
        ∃ q' : Num4, scaleNum (onePlusI * unitOfWay a b) q' = q ∧
          ∀ q'' : Num4, scaleNum (onePlusI * unitOfWay a b) q'' = q → q'' = q' := by
  obtain ⟨v, hv⟩ := each_unit_has_an_inverse a b
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · rw [scaling_by_a_product_is_scaling_by_each_in_turn]
    exact calib_paired _
  · obtain ⟨q0, hq0⟩ := paired_is_calibrated q hq
    have back : ∀ x : Num4, scaleNum v (scaleNum (unitOfWay a b) x) = x := by
      intro x
      rw [← scaling_by_a_product_is_scaling_by_each_in_turn, mul_comm, hv, scaling_by_one_changes_nothing]
    refine ⟨scaleNum v q0, ?_, fun q'' h'' => ?_⟩
    · rw [scaling_by_a_product_is_scaling_by_each_in_turn, ← scaling_by_a_product_is_scaling_by_each_in_turn
        (unitOfWay a b), hv, scaling_by_one_changes_nothing, hq0]
    · rw [scaling_by_a_product_is_scaling_by_each_in_turn, ← hq0] at h''
      have h3 := scaleNum_onePlusI_injective _ _ h''
      rw [← h3, back]

/-- 3. Conversely, a factor that reads the raw unit on one heading as a family of held rings, and reads some raw number
as one held ring on that heading, is the number of one held ring. -/
theorem a_factor_reading_the_raw_unit_as_a_family_and_some_raw_number_as_one_held_ring_is_one_held_rings_number
    (c : GaussianInt)
    (h1 : APFSib.MobiusOccupant.Bridge.PartsPaired (scaleNum c ⟨1, 0, 0, 0⟩))
    (h2 : ∃ q' : Num4, scaleNum c q' = ⟨1, 1, 0, 0⟩) :
    ∃ a b : Bool, c = onePlusI * unitOfWay a b := by
  obtain ⟨α, β⟩ := c
  obtain ⟨q', hq'⟩ := h2
  rw [scaleNum_eq] at h1 hq'
  simp only [APFSib.MobiusOccupant.Bridge.PartsPaired, Num4.mk.injEq] at h1 hq'
  obtain ⟨e1, e2, -, -⟩ := hq'
  have hpar : (α - β) % 2 = 0 := by have := h1.1; simpa using this
  have P : (α ^ 2 + β ^ 2) * (q'.r ^ 2 + q'.x ^ 2) = 2 := by
    have : (α ^ 2 + β ^ 2) * (q'.r ^ 2 + q'.x ^ 2) =
        (α * q'.r - β * q'.x) ^ 2 + (α * q'.x + β * q'.r) ^ 2 := by ring
    rw [this, e1, e2]; norm_num
  have hab : 1 ≤ q'.r ^ 2 + q'.x ^ 2 := by
    by_contra hc
    rw [not_le] at hc
    have h0 : q'.r ^ 2 + q'.x ^ 2 = 0 := by nlinarith [sq_nonneg q'.r, sq_nonneg q'.x]
    rw [h0] at P
    simp at P
  have hle : α ^ 2 + β ^ 2 ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℤ) ≤ α ^ 2 + β ^ 2)
    nlinarith
  have hα1 : α ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    have : (2 : ℤ) ≤ α := by omega
    nlinarith [sq_nonneg β]
  have hα2 : -1 ≤ α := by
    by_contra hc; rw [not_le] at hc
    have : α ≤ -2 := by omega
    nlinarith [sq_nonneg β]
  have hβ1 : β ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    have : (2 : ℤ) ≤ β := by omega
    nlinarith [sq_nonneg α]
  have hβ2 : -1 ≤ β := by
    by_contra hc; rw [not_le] at hc
    have : β ≤ -2 := by omega
    nlinarith [sq_nonneg α]
  interval_cases α <;> interval_cases β
  all_goals first
    | (exfalso; omega)
    | exact ⟨false, false, by decide⟩
    | exact ⟨true, false, by decide⟩
    | exact ⟨true, true, by decide⟩
    | exact ⟨false, true, by decide⟩

/-- 4. So a factor reads every raw number as a family of held rings and reaches every family exactly when it is the
number one held ring reads. -/
theorem a_factor_reads_every_raw_number_as_a_family_and_reaches_every_family_exactly_when_it_is_one_held_rings_number
    (c : GaussianInt) :
    ((∀ q : Num4, APFSib.MobiusOccupant.Bridge.PartsPaired (scaleNum c q)) ∧
      ∀ q : Num4, APFSib.MobiusOccupant.Bridge.PartsPaired q → ∃ q' : Num4, scaleNum c q' = q) ↔
      ∃ a b : Bool, c = ⟨APFMark.Inside.signZ a, APFMark.Inside.signZ b⟩ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b, rfl⟩ := a_factor_reading_the_raw_unit_as_a_family_and_some_raw_number_as_one_held_ring_is_one_held_rings_number
      c (h1 _) (h2 _ (by simp [APFSib.MobiusOccupant.Bridge.PartsPaired]))
    exact ⟨a, b, (one_held_ring_is_its_raw_unit_times_one_plus_i a b).symm⟩
  · rintro ⟨a, b, rfl⟩
    rw [one_held_ring_is_its_raw_unit_times_one_plus_i]
    obtain ⟨h1, h2⟩ := one_held_rings_number_reads_every_raw_number_as_a_family_and_reaches_every_family_once a b
    exact ⟨h1, fun q hq => (h2 q hq).imp fun _ h => h.1⟩

/-- 5. Any two such factors differ by a unit. -/
theorem any_two_such_factors_differ_by_a_unit :
    ∀ a b a' b' : Bool, ∃ a'' b'' : Bool,
      onePlusI * unitOfWay a' b' = (onePlusI * unitOfWay a b) * unitOfWay a'' b'' := by
  decide

end APFOne.Dictionary
