/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_in_the_one_world_the_quarter_word_every_branch_four_ticks_from_each_side_meet_at_four_places_and_part_at_eight_so_half_turn_and_half_leave_the_number_on_the_second_way
title: Every branch of the one world's quarter word, under the tube form at the origin. The first way's four ticks from context 0 (along 1, 2, 0, 1), started from the unit number on either side, reach exactly twelve places; at the four places with second coordinate nought the two fields are orthogonal and of one length, and at the eight with second coordinate two or minus two they lie on one side, each of length one. After the pair's mark with the second way at the origin, the joint at every place is these two fields times the parts the mark kept, and the second way stays at the origin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:00 Pacific: "Excellent proceed let's get as far as we can hear".
 This seat's RULING RECORD of 09:50, call 67: type the quarter word's branches. This seat's NOTE of 08:51 (the
 branches computed outside Lean). This seat's one-world file of 2026-11-28 23:25 (runFirst_columns, tick_cmul,
 run_cmul, onlyAt_cmul, made_at, and its proof of the quarter turn, which this file follows at every place).
status: Theorems about the quarter-turn one world as filed, under the tube form for the first way. Nothing is derived
 from the inputs.
statement: in words.
 1. (iTurn_zero, iPow_zero, tick_zero) A tick leaves nought where the two places it reads hold nought.
 2. (tick_reach) After a tick along an axis, a field that held nought outside a box with given parities holds nought
    outside the box one wider along that axis, with that parity turned.
 3. (four_reach) The four ticks from the unit number on either side at the origin leave nought outside the twelve
    places (plus or minus one, nought or plus or minus two, plus or minus one).
 4. (four_e1_vals, four_e2_vals) Their values at the twelve places, by computation.
 5. (meet_at_four, part_at_eight) At the four places with second coordinate nought, the two fields' parts are
    orthogonal and each field has weight two; at the eight with second coordinate two or minus two, both fields lie
    on one and the same side, each of weight one.
 6. (quarter_joint_same, quarter_joint_opp) After the pair's mark at the origin on either side with the second way
    there, the first way's four ticks leave at every place, the second way at the origin, the first way's fields
    from the two unit numbers times the parts the mark kept; with the second way anywhere else, nought.
note: With 5 and 6, a reading by the first way's place gives every branch. Where the fields meet, the second way's
 tick leaves on the first way a multiple of a unitary when the second way's parts have one length (this seat's
 quarter-turn theorem at one of the four). Where they part, the first way's side is fixed by its place and the
 number is on the second way, each part times a unit. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_in_the_one_world_the_pairs_making_and_each_ways_ticks_along_its_next_axis_read_x_exactly_turn_by_an_angle_that_never_comes_back_and_by_a_quarter_turn_about_another_axis
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.QuarterBranches
open APFBridge APFSib.WorldsWords APFSib.OneWorldWords

/-! ## 1. Nought stays nought -/

theorem iTurn_zero : iTurn (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := by
  simp [iTurn, turnInPlace, qmul]

theorem iPow_zero (n : ZMod 4) : iPow n (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ :=
  Function.iterate_fixed iTurn_zero n.val

theorem tick_zero (k : Fin 3) (l : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3) (h1 : ψ (behind k p) = ⟨0, 0, 0, 0⟩)
    (h2 : ψ (ahead k p) = ⟨0, 0, 0, 0⟩) : tickThrough k l ψ p = ⟨0, 0, 0, 0⟩ := by
  simp only [tickThrough, h1, h2]
  have hr : APFPaper6.MarkWorld.relay (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := by
    simp [APFPaper6.MarkWorld.relay]
  rw [hr, iPow_zero, iPow_zero]; rfl

/-! ## 2. Where a word of ticks can reach -/

theorem tick_reach (k : Fin 3) (l : V3 → ZMod 4) (ψ : V3 → Num4) (a b c : ℤ)
    (h : ∀ q : V3, ¬ (|q.x| ≤ a ∧ (q.x - a) % 2 = 0 ∧ |q.y| ≤ b ∧ (q.y - b) % 2 = 0 ∧ |q.z| ≤ c ∧ (q.z - c) % 2 = 0) →
      ψ q = ⟨0, 0, 0, 0⟩) :
    ∀ q : V3, ¬ (|q.x| ≤ a + (if k = 0 then 1 else 0) ∧ (q.x - (a + (if k = 0 then 1 else 0))) % 2 = 0 ∧
      |q.y| ≤ b + (if k = 1 then 1 else 0) ∧ (q.y - (b + (if k = 1 then 1 else 0))) % 2 = 0 ∧
      |q.z| ≤ c + (if k = 2 then 1 else 0) ∧ (q.z - (c + (if k = 2 then 1 else 0))) % 2 = 0) →
      tickThrough k l ψ q = ⟨0, 0, 0, 0⟩ := by
  intro q hq
  apply tick_zero
  · apply h
    fin_cases k <;> simp only [behind, abs_le] at hq ⊢ <;> simp at hq ⊢ <;> omega
  · apply h
    fin_cases k <;> simp only [ahead, abs_le] at hq ⊢ <;> simp at hq ⊢ <;> omega

theorem four_reach (e : Num4) :
    ∀ q : V3, ¬ ((q.x = 1 ∨ q.x = -1) ∧ (q.y = 0 ∨ q.y = 2 ∨ q.y = -2) ∧ (q.z = 1 ∨ q.z = -1)) →
      APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
        (onlyAt ⟨0, 0, 0⟩ e) q = ⟨0, 0, 0, 0⟩ := by
  have h0 : ∀ q : V3, ¬ (|q.x| ≤ 0 ∧ (q.x - 0) % 2 = 0 ∧ |q.y| ≤ 0 ∧ (q.y - 0) % 2 = 0 ∧ |q.z| ≤ 0 ∧
      (q.z - 0) % 2 = 0) → onlyAt ⟨0, 0, 0⟩ e q = ⟨0, 0, 0, 0⟩ := by
    intro q hq
    have hne : q ≠ ⟨0, 0, 0⟩ := by
      intro hq0; subst hq0; apply hq; simp
    simp [onlyAt, hne]
  have h1 := tick_reach 1 (APFOne.TubeForm.tubeFormLinks 1) _ 0 0 0 h0
  have h2 := tick_reach 2 (APFOne.TubeForm.tubeFormLinks 2) _ _ _ _ h1
  have h3 := tick_reach 0 (APFOne.TubeForm.tubeFormLinks 0) _ _ _ _ h2
  have h4 := tick_reach 1 (APFOne.TubeForm.tubeFormLinks 1) _ _ _ _ h3
  intro q hq
  simp only [List.map_cons, List.map_nil, APFOne.Mirror.runThrough]
  apply h4
  simp only [abs_le] at hq ⊢
  norm_num at hq ⊢
  omega

/-! ## 3. The values at the twelve places -/

theorem four_e1_vals :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, -2, -1⟩ = ⟨0, 0, 0, 1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, -2, 1⟩ = ⟨0, 0, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 0, -1⟩ = ⟨0, -1, -1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 0, 1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 2, -1⟩ = ⟨1, 0, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 2, 1⟩ = ⟨0, 1, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, -2, -1⟩ = ⟨0, 0, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, -2, 1⟩ = ⟨0, 0, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, -1⟩ = ⟨1, 0, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, 1⟩ = ⟨0, 1, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 2, -1⟩ = ⟨0, 1, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 2, 1⟩ = ⟨1, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e1]

theorem four_e2_vals :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, -2, -1⟩ = ⟨0, 0, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, -2, 1⟩ = ⟨0, 0, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 0, -1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 0, 1⟩ = ⟨0, 1, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 2, -1⟩ = ⟨0, 1, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 2, 1⟩ = ⟨-1, 0, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, -2, -1⟩ = ⟨0, 0, -1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, -2, 1⟩ = ⟨0, 0, 0, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, -1⟩ = ⟨0, -1, 0, 1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, 1⟩ = ⟨1, 0, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 2, -1⟩ = ⟨-1, 0, 0, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 2, 1⟩ = ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e2]

/-! ## 4. Where the two fields meet, and where they part -/

/-- At the four places with second coordinate nought, the fields from the two unit numbers are orthogonal and each
of weight two. -/
theorem meet_at_four :
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 0, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 0, -1⟩;
     a.r * b.r + a.x * b.x + a.y * b.y + a.z * b.z = 0 ∧ a.x * b.r - a.r * b.x + a.z * b.y - a.y * b.z = 0 ∧
     weight a = 2 ∧ weight b = 2) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 0, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 0, 1⟩;
     a.r * b.r + a.x * b.x + a.y * b.y + a.z * b.z = 0 ∧ a.x * b.r - a.r * b.x + a.z * b.y - a.y * b.z = 0 ∧
     weight a = 2 ∧ weight b = 2) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, -1⟩;
     a.r * b.r + a.x * b.x + a.y * b.y + a.z * b.z = 0 ∧ a.x * b.r - a.r * b.x + a.z * b.y - a.y * b.z = 0 ∧
     weight a = 2 ∧ weight b = 2) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, 1⟩;
     a.r * b.r + a.x * b.x + a.y * b.y + a.z * b.z = 0 ∧ a.x * b.r - a.r * b.x + a.z * b.y - a.y * b.z = 0 ∧
     weight a = 2 ∧ weight b = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e1, e2, weight]

/-- At the eight places with second coordinate two or minus two, both fields lie on one and the same side, each of
weight one. -/
theorem part_at_eight :
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, -2, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, -2, -1⟩;
     a.r = 0 ∧ a.x = 0 ∧ b.r = 0 ∧ b.x = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, -2, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, -2, 1⟩;
     a.r = 0 ∧ a.x = 0 ∧ b.r = 0 ∧ b.x = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 2, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 2, -1⟩;
     a.y = 0 ∧ a.z = 0 ∧ b.y = 0 ∧ b.z = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨-1, 2, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨-1, 2, 1⟩;
     a.y = 0 ∧ a.z = 0 ∧ b.y = 0 ∧ b.z = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, -2, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, -2, -1⟩;
     a.r = 0 ∧ a.x = 0 ∧ b.r = 0 ∧ b.x = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, -2, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, -2, 1⟩;
     a.r = 0 ∧ a.x = 0 ∧ b.r = 0 ∧ b.x = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 2, -1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 2, -1⟩;
     a.y = 0 ∧ a.z = 0 ∧ b.y = 0 ∧ b.z = 0 ∧ weight a = 1 ∧ weight b = 1) ∧
    (let a : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 2, 1⟩;
     let b : Num4 := APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 2, 1⟩;
     a.y = 0 ∧ a.z = 0 ∧ b.y = 0 ∧ b.z = 0 ∧ weight a = 1 ∧ weight b = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, v1, iTurn, turnInPlace, qmul, e1, e2, weight]

/-! ## 5. The joint after the pair's mark and the four ticks, at every place -/

theorem run_zero (L : APFOne.Quarter.LinksQ) : ∀ (ks : List (Fin 3)),
    APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) =
      fun _ => ⟨0, 0, 0, 0⟩
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, APFOne.Mirror.runThrough]
    have : tickThrough k (L k) (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ :=
      funext fun p => tick_zero k (L k) _ p rfl rfl
    rw [this]; exact run_zero L ks

/-- The second way held anywhere but the origin: after the pair's mark there and the first way's four ticks, the
joint is nought. -/
theorem quarter_joint_off (u : Bool) (v : Num4) (φ : V3 → Num4) (q1 q2 : V3) (hq2 : q2 ≠ ⟨0, 0, 0⟩) :
    APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ u (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)) q1 q2 =
      APFPaper6.TwoWaysGrid.zeroJ := by
  set Φ := APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ u (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)
  have c1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).1) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p'
    simp [Φ, hq2, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.swapJ,
      APFPaper6.TwoWaysGrid.zeroJ]
  have c2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' q2)).2) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p'
    simp [Φ, hq2, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.swapJ,
      APFPaper6.TwoWaysGrid.zeroJ]
  obtain ⟨r1, r2⟩ := runFirst_columns APFOne.TubeForm.tubeFormLinks [1, 2, 0, 1] Φ q1 q2
  rw [c1, run_zero] at r1
  rw [c2, run_zero] at r2
  beta_reduce at r1 r2
  calc APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) Φ q1 q2
      = APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst
          APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) Φ q1 q2)) :=
        (APFSib.OneWorldWords.swapJ_swapJ _).symm
    _ = APFPaper6.TwoWaysGrid.swapJ (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
        rw [show APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
          ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick) Φ q1 q2) = ((⟨0, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))
          from Prod.ext r1 r2]
    _ = APFPaper6.TwoWaysGrid.zeroJ := rfl

/-- The pair's mark made on the same side at the origin, the second way there: after the first way's four ticks, the
joint at every place of the first way, the second way at the origin, is the field from the unit number with the axis
times the part the mark kept where both are with, and the field from the unit number against it times the part where
both are against. -/
theorem quarter_joint_same (v : Num4) (φ : V3 → Num4) (q1 : V3) :
    APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)) q1
        ⟨0, 0, 0⟩ =
      APFPaper6.TwoWaysGrid.swapJ
        (APFPaper6.TwoWays.cmul (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).1.r (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).1.x
          (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
            (onlyAt ⟨0, 0, 0⟩ e1) q1),
         APFPaper6.TwoWays.cmul (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).2.y (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).2.z
          (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
            (onlyAt ⟨0, 0, 0⟩ e2) q1)) := by
  set Φ := APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ true (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)
  set J := APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)
  have hG : Φ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ = APFPaper6.TwoWaysGrid.gainPair true J := by
    simp only [Φ, J, made_at, APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  have col1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).1) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul J.1.r J.1.x e1) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e1]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have col2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).2) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul J.2.y J.2.z e2) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e2]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  obtain ⟨r1, r2⟩ := runFirst_columns APFOne.TubeForm.tubeFormLinks [1, 2, 0, 1] Φ q1 ⟨0, 0, 0⟩
  rw [col1, onlyAt_cmul, run_cmul] at r1
  rw [col2, onlyAt_cmul, run_cmul] at r2
  beta_reduce at r1 r2
  rw [← r1, ← r2, APFSib.OneWorldWords.swapJ_swapJ]

/-- The pair's mark made on opposite sides at the origin: the same, with the field from the unit number against the
axis where the first way is with and the second against, and the field from the unit number with it the other way
round. -/
theorem quarter_joint_opp (v : Num4) (φ : V3 → Num4) (q1 : V3) :
    APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
      (APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ false (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)) q1
        ⟨0, 0, 0⟩ =
      APFPaper6.TwoWaysGrid.swapJ
        (APFPaper6.TwoWays.cmul (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).2.r (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).2.x
          (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
            (onlyAt ⟨0, 0, 0⟩ e2) q1),
         APFPaper6.TwoWays.cmul (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).1.y (APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)).1.z
          (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks ([1, 2, 0, 1].map APFOne.Mirror.OneStep.tick)
            (onlyAt ⟨0, 0, 0⟩ e1) q1)) := by
  set Φ := APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ false (APFPaper6.TwoWaysGrid.pairF (onlyAt ⟨0, 0, 0⟩ v) φ)
  set J := APFPaper6.TwoWays.pairOf v (φ ⟨0, 0, 0⟩)
  have hG : Φ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ = APFPaper6.TwoWaysGrid.gainPair false J := by
    simp only [Φ, J, made_at, APFPaper6.TwoWaysGrid.pairF, onlyAt, if_true]
  have col1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).1) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul J.2.r J.2.x e2) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e2]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have col2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' ⟨0, 0, 0⟩)).2) =
      onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWays.cmul J.1.y J.1.z e1) := by
    funext p'
    by_cases h : p' = ⟨0, 0, 0⟩
    · subst h
      rw [hG]
      simp [onlyAt, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWays.cmul, e1]
    · simp [Φ, onlyAt, h, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ,
        APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  obtain ⟨r1, r2⟩ := runFirst_columns APFOne.TubeForm.tubeFormLinks [1, 2, 0, 1] Φ q1 ⟨0, 0, 0⟩
  rw [col1, onlyAt_cmul, run_cmul] at r1
  rw [col2, onlyAt_cmul, run_cmul] at r2
  beta_reduce at r1 r2
  rw [← r1, ← r2, APFSib.OneWorldWords.swapJ_swapJ]

end APFSib.QuarterBranches
