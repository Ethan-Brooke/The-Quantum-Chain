/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_one_ring_throughout_the_cross_ties_and_the_field_kept_in_step_with_one_ring_and_of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest_units
title: One ring throughout: the cross-ties and the field kept in step with one ring; and of every raw row of the
 occupant's ratio, the one-ring row holds the fewest units
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 13:37: "B - but we need to rest of it figure out", choosing (b) of call 1
 (the one world realizes "in step with one ring", at a pair of places and at every point; the master's in-steps
 stay, read as the same ratio drawn over by 1 + i). Call 2 (13:18): record 181's common scale reaches any common
 nonzero Gaussian factor, so A2's least has no common factor beyond a unit. Used: the master's cross-ties file
 (statements 7 to 9) and the field of marks (APFOne.FieldOfMarks, statements 2, 5 and 6); this packet's
 nineteenth to twenty-first files, and the companion file on the fewest units. Basis line: built against
 master 9d389c6, BASIS 58; bears on record 107 and record 181;
 no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. Write u for the raw units of two modulators' rings, n = (1 + i) u for their number.
 A. At a pair of places, in step with one ring (the master's cross-ties statements 7 to 9, at one ring):
  1. (a_gain_by_the_second_way_reads_the_modulators_gain_of_that_side) A gain by the second way of a side leaves
     a first row whose calibration is the modulators' number on that side.
  2. (with_the_first_side_the_first_modulator_alone) With the first side, the first modulator alone.
  3. (a_gain_by_the_first_way_keeps_in_step_with_one_ring_on_the_first_side_and_breaks_it_on_the_other)
  4. (any_number_of_coupled_steps_keep_in_step_with_one_ring) With both rings held, any number of coupled steps
     keep in step with one ring and the rings held.
 B. At every point (the field of marks):
  5. (in_step_with_one_ring_at_every_point_is_the_raw_units, the_masters_in_step_at_every_point_is_the_raw_units
     _drawn_over) A field is in step with one ring exactly when it is the raw units of the marks at every point;
     the master's in step, exactly when it is those raw units times 1 + i.
  6. (the_two_in_steps_never_meet_at_a_field) No field is in both with one field of marks.
  7. (a_field_in_step_with_one_ring_stays_in_step_when_the_grid_turns_and_every_point_is_knocked) Row 372's end,
     at one ring.
  8. (a_field_in_step_with_one_ring_holds_one_raw_unit_on_each_heading) At every point, one raw unit on each
     heading: one held ring each.
 C. The fewest units, said of in step. Statements 9 to 13 (a Gaussian number is made of exactly the units it
    holds; of every raw row of the occupant's ratio, the one-ring row holds fewest) are in the companion file,
    Thm_APFSib_the_fewest_units_a_gaussian_number_is_made_of_exactly_the_units_it_holds_and_of_every_raw_row_of_
    the_occupants_ratio_the_one_ring_row_holds_fewest, which this file imports.
 14. (in_step_with_one_ring_holds_two_units_and_the_masters_in_step_four) At a pair of places: two and four. At
     every point: the same (at_every_point_two_units_and_the_masters_four).
note: What it shows. Under call 1 (b) and call 2 (a): the master's cross-ties and row 372's end hold at one ring,
 and A2's least, said of "in step", is the one-ring row: it holds two raw units where the master's holds four.
 The count of units is the least number of raw units that add to a number (9), so it is what a making of the row
 out of held rings would use. Not by this file: that each raw unit costs ε (record 106, said of held ways; the
 grid's dictionary, packet 19, is what reads a raw unit as a held ring); F1 and F2; any bill, native step or whole
 trial. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneRingAtEveryPointAFieldInStepWithOneRingTheRawUnitsOfAFieldOfMarksAndTheRawUnitsANumberHolds
import Theorems.Thm_APFSib_the_fewest_units_a_gaussian_number_is_made_of_exactly_the_units_it_holds_and_of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest
import Theorems.Thm_APFSib_in_step_with_one_ring_the_raw_row_is_the_rings_raw_units_the_masters_in_step_holds_one_ring_more_the_two_never_meet_and_the_coupled_step_keeps_the_one_ring_reading
import Theorems.Thm_APFOne_cross_ties_the_coupled_turn_is_the_joints_common_quarter_turn_the_only_one_with_every_operation_a_symmetry_of_the_grid_and_a_grid_gain_is_the_modulators_drop
import Theorems.Thm_APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneRing

open APFPaper6 APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.JointCalibration
  APFSib.MobiusOccupant.InStep

/-! ## A. At a pair of places -/

/-- A.1 A gain by the second way of a side: the calibrated first row is the modulators' number on that side. -/
theorem a_gain_by_the_second_way_reads_the_modulators_gain_of_that_side (a : APFOne.GCtx) (p0 q0 : V3)
    (s : Bool) (x : APFOne.St (a, APFMark.Inside.twoModulators)) (hS : InStepOne a p0 q0 x) :
    scaleNum onePlusI
        ((APFOne.act (APFOne.Fr.grid APFMark.Inside.twoModulators (TiedGrid.Fr.mk a false q0 s)) x).1.2
          p0 q0).1 =
      MarkWorld.partOn s (APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)) := by
  unfold InStepOne at hS
  have e : ((APFOne.act (APFOne.Fr.grid APFMark.Inside.twoModulators (TiedGrid.Fr.mk a false q0 s)) x).1.2
      p0 q0).1 = MarkWorld.partOn s (x.1.2 p0 q0).1 := by
    show (TwoWaysGrid.madeSecondF q0 s x.1.2 p0 q0).1 = _
    simp [TwoWaysGrid.madeSecondF, TwoWays.gainSecond]
  rw [e, ← partOn_scaleNum, hS]

/-- A.2 With the first side, the first modulator alone. -/
theorem with_the_first_side_the_first_modulator_alone (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) (hS : InStepOne a p0 q0 x) :
    scaleNum onePlusI
        ((APFOne.act (APFOne.Fr.grid APFMark.Inside.twoModulators (TiedGrid.Fr.mk a false q0 true)) x).1.2
          p0 q0).1 =
      APFMark.Inside.numOfOne (APFMark.Inside.firstOf x.2) := by
  rw [a_gain_by_the_second_way_reads_the_modulators_gain_of_that_side a p0 q0 true x hS]
  exact (APFMark.Wired.a_gain_of_a_side_keeps_one_modulator_and_drops_the_other _ _).1

/-- A.3 A gain by the first way of the first side keeps in step with one ring; of the other side, breaks it. -/
theorem a_gain_by_the_first_way_keeps_in_step_with_one_ring_on_the_first_side_and_breaks_it_on_the_other
    (a : APFOne.GCtx) (p0 q0 : V3) (x : APFOne.St (a, APFMark.Inside.twoModulators)) (hS : InStepOne a p0 q0 x) :
    InStepOne a p0 q0
        (APFOne.act (APFOne.Fr.grid APFMark.Inside.twoModulators (TiedGrid.Fr.mk a true p0 true)) x) ∧
      ¬ InStepOne a p0 q0
        (APFOne.act (APFOne.Fr.grid APFMark.Inside.twoModulators (TiedGrid.Fr.mk a true p0 false)) x) := by
  constructor
  · unfold InStepOne at hS ⊢
    show scaleNum onePlusI (TwoWaysGrid.madeFirstF p0 true x.1.2 p0 q0).1 = _
    simp [TwoWaysGrid.madeFirstF, TwoWays.gainFirst, hS]
    rfl
  · intro h
    unfold InStepOne at h
    have h' : scaleNum onePlusI (TwoWaysGrid.madeFirstF p0 false x.1.2 p0 q0).1 =
        APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2) := h
    simp only [TwoWaysGrid.madeFirstF, if_true, TwoWays.gainFirst] at h'
    have hr := congrArg Num4.r h'
    rw [scaleNum_eq] at hr
    simp only [APFMark.Inside.numOfTwo, mul_zero, sub_zero] at hr
    exact (APFMark.Wired.a_whole_sign_is_not_nought_and_its_square_is_one _).1 hr.symm

/-- A.4 With both rings held, any number of coupled steps keep in step with one ring and the rings held. -/
theorem any_number_of_coupled_steps_keep_in_step_with_one_ring (a : APFOne.GCtx) (p0 q0 : V3) (n : Nat) :
    ∀ x : APFOne.St (a, APFMark.Inside.twoModulators),
      APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.firstOf x.2)) →
      APFPaper5.K1.SideAndRing.held (APFMark.Inside.readsCell (APFMark.Inside.secondOf x.2)) →
      InStepOne a p0 q0 x →
        InStepOne a p0 q0 ((APFOne.act (APFOne.Fr.knockBoth a))^[n] x) ∧
          APFPaper5.K1.SideAndRing.held
            (APFMark.Inside.readsCell (APFMark.Inside.firstOf ((APFOne.act (APFOne.Fr.knockBoth a))^[n] x).2)) ∧
          APFPaper5.K1.SideAndRing.held
            (APFMark.Inside.readsCell (APFMark.Inside.secondOf ((APFOne.act (APFOne.Fr.knockBoth a))^[n] x).2)) := by
  induction n with
  | zero => intro x h1 h2 hS; exact ⟨hS, h1, h2⟩
  | succ n ih =>
      intro x h1 h2 hS
      have hp := APFMark.Wired.the_two_parts_after_knocks_of_both_places 1 1 x.2
      simp only [Function.iterate_one] at hp
      have e1 : APFMark.Inside.firstOf (APFOne.act (APFOne.Fr.knockBoth a) x).2 =
          APFMark.Inside.knockIn APFMark.Inside.cellIn (APFMark.Inside.firstOf x.2) := hp.1
      have e2 : APFMark.Inside.secondOf (APFOne.act (APFOne.Fr.knockBoth a) x).2 =
          APFMark.Inside.knockIn APFMark.Inside.cellIn (APFMark.Inside.secondOf x.2) := hp.2
      have k1 := (APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h1).1
      have k2 := (APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h2).1
      rw [← e1] at k1
      rw [← e2] at k2
      rw [Function.iterate_succ_apply]
      exact ih _ k1 k2 (the_coupled_step_keeps_in_step_with_one_ring a p0 q0 x h1 h2 hS)

/-! ## B. At every point -/

/-- B.5 A field is in step with one ring exactly when it is the raw units of the marks at every point. -/
theorem in_step_with_one_ring_at_every_point_is_the_raw_units (F : V3 → Num4)
    (m : APFOne.FieldOfMarks.MarkField) : InStepOneAt F m ↔ F = unitsAt m := by
  constructor
  · intro h
    funext p
    have e := h p
    unfold APFOne.FieldOfMarks.readAt at e
    rw [the_occupants_number_is_one_plus_i_times_its_raw_units, scaleNum_onePlusI_inj] at e
    exact e
  · rintro rfl p
    unfold APFOne.FieldOfMarks.readAt unitsAt
    rw [the_occupants_number_is_one_plus_i_times_its_raw_units]

/-- B.5 The master's in step at every point is the raw units of the marks times 1 + i. -/
theorem the_masters_in_step_at_every_point_is_the_raw_units_drawn_over (F : V3 → Num4)
    (m : APFOne.FieldOfMarks.MarkField) :
    APFOne.FieldOfMarks.InStep F m ↔ F = fun p => scaleNum onePlusI (unitsAt m p) := by
  constructor
  · intro h
    funext p
    rw [h p]
    exact the_occupants_number_is_one_plus_i_times_its_raw_units _ _
  · intro h p
    rw [h]
    exact (the_occupants_number_is_one_plus_i_times_its_raw_units _ _).symm

/-- B.6 No field is in both in-steps with one field of marks. -/
theorem the_two_in_steps_never_meet_at_a_field (F : V3 → Num4) (m : APFOne.FieldOfMarks.MarkField) :
    ¬ (APFOne.FieldOfMarks.InStep F m ∧ InStepOneAt F m) := by
  rintro ⟨h, h1⟩
  have e : F ⟨0, 0, 0⟩ = scaleNum onePlusI (F ⟨0, 0, 0⟩) := (h ⟨0, 0, 0⟩).trans (h1 ⟨0, 0, 0⟩).symm
  have z := eq_scaleNum_onePlusI_self _ e
  have hr := (APFOne.FieldOfMarks.every_part_a_context_of_two_modulators_reads_is_one_or_minus_one m ⟨0, 0, 0⟩).1
  rw [← h ⟨0, 0, 0⟩, z] at hr
  rcases hr with hr | hr <;> exact absurd hr (by decide)

/-- B.7 Row 372's end at one ring: a field in step with one ring stays in step when the grid turns and every
point is knocked. -/
theorem a_field_in_step_with_one_ring_stays_in_step_when_the_grid_turns_and_every_point_is_knocked
    (F : V3 → Num4) (m : APFOne.FieldOfMarks.MarkField) (hm : APFOne.FieldOfMarks.Settled m)
    (hF : InStepOneAt F m) :
    InStepOneAt (fun p => turnInPlace ⟨0, 1, 0, 0⟩ (F p)) (APFOne.FieldOfMarks.knockAll m) := by
  intro p
  have e : scaleNum onePlusI (turnInPlace ⟨0, 1, 0, 0⟩ (F p)) =
      turnInPlace ⟨0, 1, 0, 0⟩ (scaleNum onePlusI (F p)) := (turnInPlace_uTurn_scaleNum onePlusI (F p)).symm
  show scaleNum onePlusI (turnInPlace ⟨0, 1, 0, 0⟩ (F p)) = _
  rw [e, hF p]
  exact (APFOne.FieldOfMarks.with_every_ring_settled_a_knock_at_every_point_reads_as_the_turn_in_place_at_every_point
    m hm p).symm

/-! ## C. The fewest units, said of in step (C.9 to C.13 are in the companion file) -/

/-- C.14 At a pair of places: in step with one ring holds two raw units, the master's in step four. -/
theorem in_step_with_one_ring_holds_two_units_and_the_masters_in_step_four (a : APFOne.GCtx) (p0 q0 : V3)
    (x : APFOne.St (a, APFMark.Inside.twoModulators)) :
    (InStepOne a p0 q0 x → rawUnits (x.1.2 p0 q0).1 = 2) ∧
      (APFOne.Agree a p0 q0 x → rawUnits (x.1.2 p0 q0).1 = 4) := by
  constructor
  · intro h
    rw [(in_step_with_one_ring_is_the_raw_row_of_raw_units a p0 q0 x).1 h]
    exact (of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest onePlusI (by decide) _ _).1
  · intro h
    rw [(in_step_is_the_raw_row_at_the_scale_of_families a p0 q0 x).1 h, rawUnits_of_a_multiple_of_the_raw_units]
    decide

/-- C.14 At every point: a field in step with one ring holds two raw units there, the master's four. -/
theorem at_every_point_two_units_and_the_masters_four (F : V3 → Num4) (m : APFOne.FieldOfMarks.MarkField)
    (p : V3) :
    (InStepOneAt F m → rawUnits (F p) = 2) ∧ (APFOne.FieldOfMarks.InStep F m → rawUnits (F p) = 4) := by
  constructor
  · intro h
    rw [(in_step_with_one_ring_at_every_point_is_the_raw_units F m).1 h]
    exact (of_every_raw_row_of_the_occupants_ratio_the_one_ring_row_holds_fewest onePlusI (by decide) _ _).1
  · intro h
    rw [(the_masters_in_step_at_every_point_is_the_raw_units_drawn_over F m).1 h]
    show rawUnits (scaleNum onePlusI (unitsOfTwo _ _)) = 4
    rw [rawUnits_of_a_multiple_of_the_raw_units]
    decide

/-- B.8 A field in step with one ring holds one raw unit on each heading at every point: one held ring each. -/
theorem a_field_in_step_with_one_ring_holds_one_raw_unit_on_each_heading (F : V3 → Num4)
    (m : APFOne.FieldOfMarks.MarkField) (hF : InStepOneAt F m) (p : V3) :
    unitsHeld ⟨(F p).r, (F p).x⟩ = 1 ∧ unitsHeld ⟨(F p).y, (F p).z⟩ = 1 := by
  rw [(in_step_with_one_ring_at_every_point_is_the_raw_units F m).1 hF]
  simp only [unitsAt, unitsOfTwo, unitsHeld]
  constructor
  · cases (APFMark.Inside.readsCell (m p).1).2 3 <;> cases (APFMark.Inside.readsCell (m p).1).2 7 <;> decide
  · cases (APFMark.Inside.readsCell (m p).2).2 3 <;> cases (APFMark.Inside.readsCell (m p).2).2 7 <;> decide

end APFSib.MobiusOccupant.OneRing
