/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_in_step_with_one_ring_the_raw_row_is_the_rings_raw_units_the_masters_in_step_holds_one_ring_more_the_two_never_meet_and_the_coupled_step_keeps_the_one_ring_reading
title: In step with one ring: the raw row is the rings' raw units; the master's "in step" holds one ring more; the two
 never meet; and the coupled step keeps the one-ring reading
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 12:51: "Proceed", on settling the scale of the one world's "in step". Used:
 the one world's "in step" (APFOne.Agree) and its coupled step (APFOne.Fr.knockBoth); the master's knock of both
 places as the turn in place by the unit (APFMark.Wired); this packet's nineteenth and twentieth files (scaleNum,
 onePlusI, unitOfWay, twoI, jcalib, one_held_ring_is_its_raw_unit_times_one_plus_i). Basis line: built against master
 ea5791c, BASIS 58; bears on record 107; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. Write R for the first way's row of the raw joint at a pair of places, n for the number the two
 modulators read as, and u for the raw units of their two rings.
 1. (the_occupants_number_is_one_plus_i_times_its_raw_units) n is u calibrated by 1 + i: each heading of n is one
    held ring.
 2. (in_step_is_the_raw_row_at_the_scale_of_families) The master's "in step" says R = (1 + i) u.
 3. (in_step_with_one_ring_is_the_raw_row_of_raw_units) "In step with one ring" says R = u: each raw unit of R is one
    held ring, as on the grid.
 4. (in_step_and_in_step_with_one_ring_never_meet) No state is in both.
 5. (in_step_calibrated, in_step_with_one_ring_calibrated) Calibrated by 2i: the master's "in step" makes the row
    2i (1 + i) u, each entry one ring more than a pair of held rings; "in step with one ring" makes it 2i u, each
    entry one pair of held rings (a raw joint unit times 2i, as in the twentieth file).
 6. (in_step_reads_two_rings_on_the_first_way, in_step_with_one_ring_reads_one_ring_on_the_first_way,
    one_ring_and_two_rings) As a pair of the first way's number and n: the master's "in step" gives the first way
    two held rings on its first heading (ways FF and TF); "in step with one ring" gives it one (way FF).
 7. (the_joint_does_not_place_the_extra_ring) The joint row alone does not say which way holds the extra ring: two
    rings on the first way with n on the second is the same row as one ring on the first way with n calibrated
    again on the second.
 8. (the_coupled_step_keeps_in_step_with_one_ring) With both rings held, the coupled step keeps "in step with one
    ring", as the master's statement 7 keeps "in step".
note: What it shows. Read through the grid's calibration by 1 + i and the joint calibration by 2i, the master's "in
 step" sets a raw row equal to a number at the scale of families, so its calibrated row holds one ring more per entry
 than a pair of held rings. "In step with one ring" is the reading at one ring per raw unit, and the coupled step
 keeps it. Not by this file: which reading the master should use (the author's or the builder's call); which way
 the extra ring belongs to (7 shows the row does not fix it); that a physical step is the occupant's moves done to
 it (F1, F2); any bill, native step or whole trial. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_InStepWithOneRingTheRawJointRowCalibratedOnTheSecondWayIsTheOccupantsNumberAndTheFirstWaysOneRingAndTwoRings
import Theorems.Thm_APFSib_the_one_world_is_the_world_of_families_of_pairs_of_held_rings_by_two_i_on_every_joint_a_raw_joint_unit_is_one_pair_and_every_record_guard_and_step_is_kept
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step

set_option autoImplicit false

namespace APFSib.MobiusOccupant.InStep

open APFPaper6 APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.JointCalibration

/-! ## A. Scales -/

/-- A. Scaling by a product is scaling twice. -/
theorem scaleNum_mul (c d : GaussianInt) (q : Num4) : scaleNum (c * d) q = scaleNum c (scaleNum d q) := by
  rw [scaleNum_eq, scaleNum_eq, scaleNum_eq]
  apply Num4.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- A. Scaling by 2i is scaling by 1 + i twice. -/
theorem scaleNum_twoI (q : Num4) : scaleNum twoI q = scaleNum onePlusI (scaleNum onePlusI q) := by
  rw [← one_plus_i_twice_is_two_i, scaleNum_mul]

/-- A. The first way's row of a pair is the second way's number scaled by the first way's first heading. -/
theorem first_row_of_pairOf (a b : Num4) : (TwoWays.pairOf a b).1 = scaleNum ⟨a.r, a.x⟩ b := by
  rw [scaleNum_eq]
  simp only [TwoWays.pairOf, TwoWays.cmul]

/-- A. The calibrated joint's first row is the raw first row scaled by 2i. -/
theorem first_row_of_jcalib (Ψ : TwoWaysGrid.JField) (p q : V3) :
    (jcalib Ψ p q).1 = scaleNum twoI (Ψ p q).1 := rfl

/-- A. Scaling by 1 + i loses nothing (the nineteenth file's lemma, restated for use here). -/
theorem scaleNum_onePlusI_inj (q q' : Num4) : scaleNum onePlusI q = scaleNum onePlusI q' ↔ q = q' :=
  ⟨scaleNum_onePlusI_injective q q', fun h => h ▸ rfl⟩

/-- A. Scaling by 2i loses nothing. -/
theorem scaleNum_twoI_inj (q q' : Num4) : scaleNum twoI q = scaleNum twoI q' ↔ q = q' := by
  rw [scaleNum_twoI, scaleNum_twoI, scaleNum_onePlusI_inj, scaleNum_onePlusI_inj]

/-! ## B. The occupant's number and the raw row -/

/-- B.1 The two modulators' number is the raw units of their rings calibrated by 1 + i. -/
theorem the_occupants_number_is_one_plus_i_times_its_raw_units (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) :
    APFMark.Inside.numOfTwo z1 z2 = scaleNum onePlusI (unitsOfTwo z1 z2) := by
  have e1 := one_held_ring_is_its_raw_unit_times_one_plus_i ((APFMark.Inside.readsCell z1).2 3)
    ((APFMark.Inside.readsCell z1).2 7)
  have e2 := one_held_ring_is_its_raw_unit_times_one_plus_i ((APFMark.Inside.readsCell z2).2 3)
    ((APFMark.Inside.readsCell z2).2 7)
  rw [Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul] at e1 e2
  dsimp only at e1 e2
  rw [scaleNum_eq]
  apply Num4.ext <;> simp only [APFMark.Inside.numOfTwo, unitsOfTwo] <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- B.2 The master's "in step": the raw row is the rings' raw units at the scale of families. -/
theorem in_step_is_the_raw_row_at_the_scale_of_families (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    APFOne.Agree a p0 q0 x ↔
      (x.1.2 p0 q0).1 = scaleNum onePlusI (unitsOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)) := by
  unfold APFOne.Agree
  rw [the_occupants_number_is_one_plus_i_times_its_raw_units]

/-- B.3 In step with one ring: the raw row is the rings' raw units. -/
theorem in_step_with_one_ring_is_the_raw_row_of_raw_units (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    InStepOne a p0 q0 x ↔
      (x.1.2 p0 q0).1 = unitsOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2) := by
  unfold InStepOne
  rw [the_occupants_number_is_one_plus_i_times_its_raw_units, scaleNum_onePlusI_inj]

/-- B.4 The raw units of two rings are never zero. -/
theorem unitsOfTwo_ne_zero (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) :
    unitsOfTwo z1 z2 ≠ ⟨0, 0, 0, 0⟩ := by
  intro h
  rw [Num4.ext_iff] at h
  simp only [unitsOfTwo] at h
  obtain ⟨h1, h2, -, -⟩ := h
  revert h1 h2
  cases (APFMark.Inside.readsCell z1).2 3 <;> cases (APFMark.Inside.readsCell z1).2 7 <;> decide

/-- B.4 A number equal to itself scaled by 1 + i is zero. -/
theorem eq_scaleNum_onePlusI_self (q : Num4) (h : q = scaleNum onePlusI q) : q = ⟨0, 0, 0, 0⟩ := by
  rw [scaleNum_eq, Num4.ext_iff] at h
  simp only [onePlusI] at h
  apply Num4.ext <;> dsimp only <;> omega

/-- B.4 No state is both in step and in step with one ring. -/
theorem in_step_and_in_step_with_one_ring_never_meet (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    ¬ (APFOne.Agree a p0 q0 x ∧ InStepOne a p0 q0 x) := by
  rintro ⟨hA, h1⟩
  rw [in_step_is_the_raw_row_at_the_scale_of_families] at hA
  rw [in_step_with_one_ring_is_the_raw_row_of_raw_units] at h1
  rw [h1] at hA
  exact unitsOfTwo_ne_zero _ _ (eq_scaleNum_onePlusI_self _ hA)

/-! ## C. Calibrated by 2i -/

/-- C.5 The master's "in step", calibrated: each entry 2i times a family, one ring more than a pair. -/
theorem in_step_calibrated (a : APFOne.GCtx) (p0 q0 : V3) (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    APFOne.Agree a p0 q0 x ↔
      (jcalib x.1.2 p0 q0).1 =
        scaleNum twoI (scaleNum onePlusI (unitsOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2))) := by
  rw [in_step_is_the_raw_row_at_the_scale_of_families, first_row_of_jcalib, scaleNum_twoI_inj]

/-- C.5 In step with one ring, calibrated: each entry 2i times one raw unit, one pair of held rings. -/
theorem in_step_with_one_ring_calibrated (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    InStepOne a p0 q0 x ↔
      (jcalib x.1.2 p0 q0).1 = scaleNum twoI (unitsOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)) := by
  rw [in_step_with_one_ring_is_the_raw_row_of_raw_units, first_row_of_jcalib, scaleNum_twoI_inj]

/-- C.6 One held ring of way FF on the first heading, and two held rings of ways FF and TF. -/
theorem one_ring_and_two_rings :
    (⟨oneRingFF.r, oneRingFF.x⟩ : GaussianInt) = onePlusI * unitOfWay false false ∧
      oneRingFF.y = 0 ∧ oneRingFF.z = 0 ∧
      (⟨twoRingsFFTF.r, twoRingsFFTF.x⟩ : GaussianInt) =
        onePlusI * (unitOfWay false false + unitOfWay true false) ∧
      twoRingsFFTF.y = 0 ∧ twoRingsFFTF.z = 0 := by
  decide

/-- C.6 The master's "in step" reads as two rings on the first way's first heading, paired with n. -/
theorem in_step_reads_two_rings_on_the_first_way (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    APFOne.Agree a p0 q0 x ↔
      (jcalib x.1.2 p0 q0).1 =
        (TwoWays.pairOf twoRingsFFTF
          (APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2))).1 := by
  rw [first_row_of_pairOf, first_row_of_jcalib]
  exact (scaleNum_twoI_inj _ _).symm

/-- C.6 In step with one ring reads as one ring on the first way's first heading, paired with n. -/
theorem in_step_with_one_ring_reads_one_ring_on_the_first_way (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    InStepOne a p0 q0 x ↔
      (jcalib x.1.2 p0 q0).1 =
        (TwoWays.pairOf oneRingFF
          (APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2))).1 := by
  rw [first_row_of_pairOf, first_row_of_jcalib, scaleNum_twoI]
  have e : (⟨oneRingFF.r, oneRingFF.x⟩ : GaussianInt) = onePlusI := rfl
  rw [e, scaleNum_onePlusI_inj]
  rfl

/-- C.7 The row alone does not place the extra ring: two rings on the first way with n, or one ring on the first
way with n calibrated again. -/
theorem the_joint_does_not_place_the_extra_ring (n : Num4) :
    (TwoWays.pairOf twoRingsFFTF n).1 = (TwoWays.pairOf oneRingFF (scaleNum onePlusI n)).1 := by
  rw [first_row_of_pairOf, first_row_of_pairOf, ← scaleNum_mul]
  rfl

/-! ## D. The coupled step -/

/-- D.8 With both rings held, the coupled step keeps "in step with one ring". -/
theorem the_coupled_step_keeps_in_step_with_one_ring (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators))
    (h1 : APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.firstOf x.2)))
    (h2 : APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.secondOf x.2)))
    (hS : InStepOne a p0 q0 x) :
    InStepOne a p0 q0 (APFOne.act (APFOne.Fr.knockBoth a) x) := by
  unfold InStepOne at hS ⊢
  show scaleNum onePlusI (turnInPlace APFOne.uTurn (x.1.2 p0 q0).1) =
    APFMark.Inside.numOfTwo
      (APFMark.Inside.firstOf (APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2)))
      (APFMark.Inside.secondOf (APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2)))
  rw [APFMark.Wired.in_one_context_a_knock_of_each_place_is_the_turn_in_place_by_the_unit x.2 h1 h2,
    ← turnInPlace_uTurn_scaleNum, hS]
  rfl

end APFSib.MobiusOccupant.InStep
