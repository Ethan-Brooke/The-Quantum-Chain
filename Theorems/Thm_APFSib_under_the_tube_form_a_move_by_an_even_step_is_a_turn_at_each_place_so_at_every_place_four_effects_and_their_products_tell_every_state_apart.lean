/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_under_the_tube_form_a_move_by_an_even_step_is_a_turn_at_each_place_so_at_every_place_four_effects_and_their_products_tell_every_state_apart
title: The count of a state at every place under the tube form. A list with no making read from places moved by a step gives the row of the links read from moved places; a turn of the links at each place leaves the overlap of every row's two entries; under the tube form a move by a step with even first and second coordinates is a turn at each place. So from the four class bases the four ticks along the first axis, the second, the first and the first give at every place an effect with off-corner of real part plus or minus an eighth, and at every place four effects tell every two states apart and products of two effects tell every two hermitian four by four matrices apart
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 20:40 Pacific: "OK, this is my formal permission to proceed with all
 proposed changes", read as calls 61 to 66 of this seat's tee-up as advised; call 63 types the count at every place
 under the tube form. The tube form's record (APFOne.TubeForm: the loop counts of the tube form read from places
 moved by an even step, and the four classes of place); APFOne.Quarter (two ways of linking are one turn apart
 exactly when their loop counts agree); APFOne.Mirror (a run through turned links); the bridge, row 112; this seat's
 files of 19:52 (invisible patterns) and 20:16 (the count at the origin). The witness word is the four ticks of the
 tube form's witness row, run from each class base (an exact script, scripts/deep/witness.py, gave the four values
 first; here they are typed).
status: Theorems about the bridge as the builder filed it, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. A list with no making, read at a place moved by a step and an outcome moved by the same step, gives the row that
    the links read from places moved by that step give at the place and the outcome.
 2. A turn of the links at each place leaves star of a row's first entry times its second.
 3. Under the tube form, read from places moved by a step whose first two coordinates are even, the links are a turn
    of the tube form at each place.
 4. From the bases (0,0,0), (1,0,0), (0,1,0), (1,1,0), the four ticks along the first axis, the second, the first and
    the first, read at (1,1,0), (0,1,0), (1,0,0), (0,0,0) on the sides true, false, true, false, give overlaps of real
    part minus two, two, two, minus two. So from every place some outcome of that word has an overlap of real part
    plus or minus two, the outcome is one the word reaches, and the effect there has off-corner of real part plus or
    minus an eighth.
 5. Under the tube form, at every place: four effects tell every two hermitian matrices apart (no tick read with the
    axis, no tick read against it, one tick along the first axis read ahead with the axis, and the word of 4), so two
    states that every effect weighs alike have one matrix; and the kronecker products of two effects tell every two
    hermitian four by four matrices apart.
note: This is the count, not the closure reading: 5 says the effects read every number of a state at every place, not
 that every effect is approached; the effect clause stays open. The sign of the fourth effect's off-corner turns with
 the class of the place. No clause of the far end asks a composite's effects to be read whole.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_count_of_a_state_where_twice_the_links_are_invisible_two_states_weigh_alike_and_under_the_tube_form_four_effects_and_their_products_tell_every_state_apart
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.CountEverywhere
open APFBridge

theorem val_one : (1 : ZMod 4).val = 1 := rfl

theorem val_two : (2 : ZMod 4).val = 2 := rfl

theorem val_neg_two : (-2 : ZMod 4).val = 2 := rfl

theorem base00_e1 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 1, 0⟩ = ⟨-1, 1, 0, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, val_two, iTurn, turnInPlace, qmul, e1]

theorem base00_e2 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 1, 0⟩ = ⟨1, -1, -1, 0⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, val_two, iTurn, turnInPlace, qmul, e2]

theorem base10_e1 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨1, 0, 0⟩ e1) ⟨0, 1, 0⟩ = ⟨-1, 0, 1, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, iTurn, turnInPlace, qmul, e1]

theorem base10_e2 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨1, 0, 0⟩ e2) ⟨0, 1, 0⟩ = ⟨0, 1, 1, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, iTurn, turnInPlace, qmul, e2]

theorem base01_e1 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨0, 1, 0⟩ e1) ⟨1, 0, 0⟩ = ⟨1, -1, 1, 0⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_neg_two, iTurn, turnInPlace, qmul, e1]

theorem base01_e2 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨0, 1, 0⟩ e2) ⟨1, 0, 0⟩ = ⟨1, -1, 0, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_neg_two, iTurn, turnInPlace, qmul, e2]

theorem base11_e1 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨1, 1, 0⟩ e1) ⟨0, 0, 0⟩ = ⟨0, -1, 1, 1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, iTurn, turnInPlace, qmul, e1]

theorem base11_e2 : APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0]
    (onlyAt ⟨1, 1, 0⟩ e2) ⟨0, 0, 0⟩ = ⟨-1, 0, -1, -1⟩ := by
  simp [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom,
    APFPaper6.MarkWorld.relay, iPow, val_one, iTurn, turnInPlace, qmul, e2]

theorem moveWord_of_noMake (a : V3) : ∀ l : List APFOne.Mirror.OneStep, NoMake l → APFOne.TubeForm.moveWord a l = l
  | [], _ => rfl
  | st :: l, h => by
    have ht : APFOne.TubeForm.moveWord a l = l := moveWord_of_noMake a l (noMake_tail h)
    cases st with
    | tick k => simp only [APFOne.TubeForm.moveWord, List.map_cons] at ht ⊢; rw [ht]; rfl
    | knock => simp only [APFOne.TubeForm.moveWord, List.map_cons] at ht ⊢; rw [ht]; rfl
    | make q s => exact absurd rfl (h _ List.mem_cons_self q s)

/-- A list with no making, read at a moved place and a moved outcome, gives the row of the links read from moved
places. -/
theorem row_move (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) (a b q : V3)
    (s : Bool) :
    row L l (APFOne.TubeForm.vadd b a) (APFOne.TubeForm.vadd q a) s = row (APFOne.TubeForm.pullLinks a L) l b q s := by
  have h : ∀ v : Num4, APFOne.Mirror.runThrough L l (onlyAt (APFOne.TubeForm.vadd b a) v) (APFOne.TubeForm.vadd q a) =
      APFOne.Mirror.runThrough (APFOne.TubeForm.pullLinks a L) l (onlyAt b v) q := by
    intro v
    rw [APFOne.TubeForm.onlyAt_move, ← moveWord_of_noMake a l hl, APFOne.TubeForm.runThrough_move,
      moveWord_of_noMake a l hl]
    simp only [APFOne.TubeForm.moveField, APFOne.TubeForm.vsub_vadd]
  funext i
  fin_cases i <;> simp [row, h]

/-- A turn of the links at each place leaves the overlap of a row's two entries. -/
theorem overlap_turn (g : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (b q : V3)
    (s : Bool) :
    star (row (APFOne.Quarter.turnLinksAll g L) l b q s 0) * row (APFOne.Quarter.turnLinksAll g L) l b q s 1 =
      star (row L l b q s 0) * row L l b q s 1 := by
  have h : ∀ v : Num4, Complex.I ^ (g b).val *
      cpart s (APFOne.Mirror.runThrough (APFOne.Quarter.turnLinksAll g L) l (onlyAt b v) q) =
        Complex.I ^ (g q).val * cpart s (APFOne.Mirror.runThrough L l (onlyAt b v) q) := by
    intro v
    have e := APFOne.Mirror.runThrough_turned g L l (onlyAt b v)
    rw [← APFOne.TubeForm.onlyAt_turned, APFSib.Invisible.onlyAt_iPow, APFSib.Invisible.run_common_turn] at e
    have e2 := congrArg (fun F => cpart s (F q)) e
    simp only [turnAtEach, APFSib.Invisible.cpart_iPow] at e2
    exact e2
  have hu := APFSib.Invisible.star_I_pow_mul (g b).val
  have hw := APFSib.Invisible.star_I_pow_mul (g q).val
  have h1 := h e1
  have h2 := h e2
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one]
  set A' := cpart s (APFOne.Mirror.runThrough (APFOne.Quarter.turnLinksAll g L) l (onlyAt b e1) q)
  set B' := cpart s (APFOne.Mirror.runThrough (APFOne.Quarter.turnLinksAll g L) l (onlyAt b e2) q)
  set A := cpart s (APFOne.Mirror.runThrough L l (onlyAt b e1) q)
  set B := cpart s (APFOne.Mirror.runThrough L l (onlyAt b e2) q)
  calc star A' * B' = (star (Complex.I ^ (g b).val) * Complex.I ^ (g b).val) * (star A' * B') := by rw [hu, one_mul]
    _ = star (Complex.I ^ (g b).val * A') * (Complex.I ^ (g b).val * B') := by rw [star_mul]; ring
    _ = star (Complex.I ^ (g q).val * A) * (Complex.I ^ (g q).val * B) := by rw [h1, h2]
    _ = (star (Complex.I ^ (g q).val) * Complex.I ^ (g q).val) * (star A * B) := by rw [star_mul]; ring
    _ = star A * B := by rw [hw, one_mul]

theorem nm_w : NoMake [.tick 0, .tick 1, .tick 0, .tick 0] := by
  intro st hst q s h
  subst h
  simp at hst

/-- The tube form read from places moved by a step whose first two coordinates are even is a turn of the tube form
at each place. -/
theorem tube_pull_even (a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    ∃ g : V3 → ZMod 4, APFOne.Quarter.turnLinksAll g APFOne.TubeForm.tubeFormLinks =
      APFOne.TubeForm.pullLinks a APFOne.TubeForm.tubeFormLinks :=
  (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    (APFOne.TubeForm.pullLinks a APFOne.TubeForm.tubeFormLinks) APFOne.TubeForm.tubeFormLinks).2
    (APFOne.TubeForm.the_tube_form_read_from_places_moved_by_an_even_step_has_the_tube_forms_loop_counts a hx hy)

theorem overlap_base00 : (star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨0, 0, 0⟩
    ⟨1, 1, 0⟩ true 0) * row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨0, 0, 0⟩
    ⟨1, 1, 0⟩ true 1).re = -2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, base00_e1, base00_e2]
  simp [cpart]
  norm_num

theorem overlap_base10 : (star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨1, 0, 0⟩
    ⟨0, 1, 0⟩ false 0) * row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨1, 0, 0⟩
    ⟨0, 1, 0⟩ false 1).re = 2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, base10_e1, base10_e2]
  simp [cpart]
  norm_num

theorem overlap_base01 : (star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨0, 1, 0⟩
    ⟨1, 0, 0⟩ true 0) * row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨0, 1, 0⟩
    ⟨1, 0, 0⟩ true 1).re = 2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, base01_e1, base01_e2]
  simp [cpart]
  norm_num

theorem overlap_base11 : (star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨1, 1, 0⟩
    ⟨0, 0, 0⟩ false 0) * row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] ⟨1, 1, 0⟩
    ⟨0, 0, 0⟩ false 1).re = -2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, base11_e1, base11_e2]
  simp [cpart]
  norm_num

/-- The overlap at a place moved by an even step is the overlap at the place. -/
theorem overlap_moved (b a q0 : V3) (s : Bool) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] (APFOne.TubeForm.vadd b a)
      (APFOne.TubeForm.vadd q0 a) s 0) *
      row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] (APFOne.TubeForm.vadd b a)
        (APFOne.TubeForm.vadd q0 a) s 1 =
    star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] b q0 s 0) *
      row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] b q0 s 1 := by
  obtain ⟨g, hg⟩ := tube_pull_even a hx hy
  rw [row_move _ _ nm_w a b q0 s, ← hg, overlap_turn]

/-- Under the tube form, from every place, the four ticks along the first axis, the second, the first and the first
give an outcome whose row has entries with an overlap of real part two or minus two. -/
theorem witness_everywhere (p : V3) :
    ∃ (q : V3) (s : Bool), (star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] p q s 0) *
      row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] p q s 1).re ≠ 0 := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · have key := overlap_moved ⟨0, 0, 0⟩ (APFOne.TubeForm.vsub p ⟨0, 0, 0⟩) ⟨1, 1, 0⟩ true
      (by simp only [APFOne.TubeForm.vsub]; omega) (by simp only [APFOne.TubeForm.vsub]; omega)
    rw [APFOne.TubeForm.vadd_vsub_self] at key
    refine ⟨APFOne.TubeForm.vadd ⟨1, 1, 0⟩ (APFOne.TubeForm.vsub p ⟨0, 0, 0⟩), true, ?_⟩
    rw [key, overlap_base00]; norm_num
  · have key := overlap_moved ⟨0, 1, 0⟩ (APFOne.TubeForm.vsub p ⟨0, 1, 0⟩) ⟨1, 0, 0⟩ true
      (by simp only [APFOne.TubeForm.vsub]; omega) (by simp only [APFOne.TubeForm.vsub]; omega)
    rw [APFOne.TubeForm.vadd_vsub_self] at key
    refine ⟨APFOne.TubeForm.vadd ⟨1, 0, 0⟩ (APFOne.TubeForm.vsub p ⟨0, 1, 0⟩), true, ?_⟩
    rw [key, overlap_base01]; norm_num
  · have key := overlap_moved ⟨1, 0, 0⟩ (APFOne.TubeForm.vsub p ⟨1, 0, 0⟩) ⟨0, 1, 0⟩ false
      (by simp only [APFOne.TubeForm.vsub]; omega) (by simp only [APFOne.TubeForm.vsub]; omega)
    rw [APFOne.TubeForm.vadd_vsub_self] at key
    refine ⟨APFOne.TubeForm.vadd ⟨0, 1, 0⟩ (APFOne.TubeForm.vsub p ⟨1, 0, 0⟩), false, ?_⟩
    rw [key, overlap_base10]; norm_num
  · have key := overlap_moved ⟨1, 1, 0⟩ (APFOne.TubeForm.vsub p ⟨1, 1, 0⟩) ⟨0, 0, 0⟩ false
      (by simp only [APFOne.TubeForm.vsub]; omega) (by simp only [APFOne.TubeForm.vsub]; omega)
    rw [APFOne.TubeForm.vadd_vsub_self] at key
    refine ⟨APFOne.TubeForm.vadd ⟨0, 0, 0⟩ (APFOne.TubeForm.vsub p ⟨1, 1, 0⟩), false, ?_⟩
    rw [key, overlap_base11]; norm_num

theorem mem_nil_at (p : V3) : p ∈ reach {p} [] := by simp [reach]

theorem mem_x_at (p : V3) : (⟨p.x + 1, p.y, p.z⟩ : V3) ∈ reach {p} [.tick 0] := by
  simp [reach, ahead, behind]

theorem eff_with_at (L : APFOne.Quarter.LinksQ) (p : V3) :
    effOf L p ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, true⟩}⟩ = Matrix.of ![![1, 0], ![0, 0]] := by
  funext i j
  rw [APFSib.Tomography.effOf_single]
  fin_cases i <;> fin_cases j <;>
    simp [row, outer, APFOne.Mirror.runThrough, onlyAt, cpart, e1, e2, ticks, APFSib.Tomography.c_one,
      APFSib.Tomography.c_zero]

theorem eff_against_at (L : APFOne.Quarter.LinksQ) (p : V3) :
    effOf L p ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, false⟩}⟩ = Matrix.of ![![0, 0], ![0, 1]] := by
  funext i j
  rw [APFSib.Tomography.effOf_single]
  fin_cases i <;> fin_cases j <;>
    simp [row, outer, APFOne.Mirror.runThrough, onlyAt, cpart, e1, e2, ticks, APFSib.Tomography.c_one,
      APFSib.Tomography.c_zero]

theorem back_x (p : V3) : behind 0 (⟨p.x + 1, p.y, p.z⟩ : V3) = p := by
  simp [behind]

theorem tick_from_e1_at (p : V3) :
    cpart true (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0] (onlyAt p e1)
      ⟨p.x + 1, p.y, p.z⟩) = 1 := by
  simp only [APFOne.Mirror.runThrough]
  rw [cpart_tick_true, back_x]
  simp [onlyAt, APFOne.TubeForm.tubeFormLinks, cpart, e1, APFSib.Tomography.c_one, APFSib.Tomography.c_zero]

theorem tick_from_e2_at (p : V3) :
    cpart true (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0] (onlyAt p e2)
      ⟨p.x + 1, p.y, p.z⟩) = Complex.I := by
  simp only [APFOne.Mirror.runThrough]
  rw [cpart_tick_true, back_x]
  simp [onlyAt, APFOne.TubeForm.tubeFormLinks, cpart, e2, APFSib.Tomography.c_one, APFSib.Tomography.c_zero]

theorem eff_one_tick_at (p : V3) :
    effOf APFOne.TubeForm.tubeFormLinks p ⟨⟨[.tick 0], APFSib.Tomography.nm_x⟩, {⟨⟨_, mem_x_at p⟩, true⟩}⟩ =
      Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]] := by
  funext i j
  rw [APFSib.Tomography.effOf_single]
  have hr : row APFOne.TubeForm.tubeFormLinks [.tick 0] p ⟨p.x + 1, p.y, p.z⟩ true = ![1, Complex.I] := by
    funext k
    fin_cases k <;> simp [row, tick_from_e1_at, tick_from_e2_at]
  simp only [hr]
  have ht : ticks [APFOne.Mirror.OneStep.tick 0] = 1 := rfl
  rw [ht]
  fin_cases i <;> fin_cases j <;> simp [outer, Complex.conj_I] <;> ring_nf

/-- A row with an entry not nought is read at a place the list reaches. -/
theorem mem_of_row_ne (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) (p q : V3)
    (s : Bool) (h : star (row L l p q s 0) * row L l p q s 1 ≠ 0) : q ∈ reach {p} l := by
  by_contra hq
  have h0 := APFBridge.run_zero_off L l {p} (onlyAt p e1) hl
    (fun r hr => by simp only [Finset.mem_singleton] at hr; simp [onlyAt, hr]) q hq
  apply h
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one, h0]
  cases s <;> simp [cpart, APFSib.Tomography.c_zero]

/-- Under the tube form, at every place, an effect of the bridge whose off-corner has real part not nought. -/
theorem an_effect_with_real_off_corner (p : V3) :
    ∃ x : Eff p, (effOf APFOne.TubeForm.tubeFormLinks p x 0 1).re ≠ 0 := by
  obtain ⟨q, s, hne⟩ := witness_everywhere p
  have hne' : star (row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] p q s 0) *
      row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 0, .tick 0] p q s 1 ≠ 0 := by
    intro h0; apply hne; rw [h0, Complex.zero_re]
  refine ⟨⟨⟨_, nm_w⟩, {⟨⟨q, mem_of_row_ne _ _ nm_w p q s hne'⟩, s⟩}⟩, ?_⟩
  rw [APFSib.Tomography.effOf_single]
  simp only [outer]
  have ht : ticks [APFOne.Mirror.OneStep.tick 0, .tick 1, .tick 0, .tick 0] = 4 := rfl
  rw [ht, Complex.re_ofReal_mul]
  exact mul_ne_zero (by norm_num) hne

/-- The four effects tell apart hermitian matrices whenever the fourth is hermitian with off-corner of real part not
nought. -/
theorem four_separate_hermitian_ne (M E : Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ i j, M j i = star (M i j))
    (hE : E 1 0 = star (E 0 1)) (he : (E 0 1).re ≠ 0)
    (h1 : (APFTarget.tr (M * Matrix.of ![![1, 0], ![0, 0]])).re = 0)
    (h2 : (APFTarget.tr (M * Matrix.of ![![0, 0], ![0, 1]])).re = 0)
    (h3 : (APFTarget.tr (M * Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]])).re = 0)
    (h4 : (APFTarget.tr (M * E)).re = 0) : M = 0 := by
  rw [APFSib.Tomography.tr_two] at h1 h2 h3 h4
  have d00 : M 0 0 = 0 := by
    have := congrArg Complex.im (hM 0 0)
    simp at this
    apply Complex.ext
    · simpa using h1
    · rw [Complex.zero_im]; linarith
  have d11 : M 1 1 = 0 := by
    have := congrArg Complex.im (hM 1 1)
    simp at this
    apply Complex.ext
    · simpa using h2
    · rw [Complex.zero_im]; linarith
  have d10 := hM 0 1
  have hi : (M 0 1).im = 0 := by
    rw [d00, d11, d10] at h3
    simp [Complex.mul_re] at h3
    linarith
  have hr : (M 0 1).re = 0 := by
    rw [d00, d11, d10, hE] at h4
    simp [Complex.mul_re, hi] at h4
    exact h4.resolve_right he
  have d01 : M 0 1 = 0 := Complex.ext hr hi
  funext i j
  fin_cases i <;> fin_cases j
  · exact d00
  · exact d01
  · show M 1 0 = 0
    rw [d10, d01, star_zero]
  · exact d11

/-- The same four tell apart all matrices, by complex weights. -/
theorem four_separate_all_ne (N E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E 1 0 = star (E 0 1)) (he : (E 0 1).re ≠ 0)
    (h1 : APFTarget.tr (N * Matrix.of ![![1, 0], ![0, 0]]) = 0)
    (h2 : APFTarget.tr (N * Matrix.of ![![0, 0], ![0, 1]]) = 0)
    (h3 : APFTarget.tr (N * Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]]) = 0)
    (h4 : APFTarget.tr (N * E) = 0) : N = 0 := by
  rw [APFSib.Tomography.tr_two] at h1 h2 h3 h4
  simp at h1 h2 h3
  have h10 : N 1 0 = N 0 1 := by
    rw [h1, h2] at h3
    linear_combination (-2 * Complex.I) * h3 + (N 1 0 - N 0 1) * Complex.I_sq
  have hs : E 1 0 + E 0 1 = ((2 * (E 0 1).re : ℝ) : ℂ) := by
    rw [hE]
    apply Complex.ext
    · simp; ring
    · simp
  have h01 : N 0 1 = 0 := by
    rw [h1, h2, h10] at h4
    have : N 0 1 * (E 1 0 + E 0 1) = 0 := by linear_combination h4
    rw [hs] at this
    have hne : ((2 * (E 0 1).re : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact mul_ne_zero two_ne_zero he
    exact (mul_eq_zero.mp this).resolve_right hne
  funext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h01
  · show N 1 0 = 0
    rw [h10, h01]
  · exact h2

/-- Under the tube form, at every place, two hermitian matrices that every effect of the bridge weighs alike are
equal. -/
theorem under_the_tube_form_at_every_place_two_hermitian_matrices_weighed_alike_by_every_effect_are_equal (p : V3)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : APFTarget.Herm A) (hB : APFTarget.Herm B)
    (h : ∀ x : Eff p, (APFTarget.tr (A * effOf APFOne.TubeForm.tubeFormLinks p x)).re =
      (APFTarget.tr (B * effOf APFOne.TubeForm.tubeFormLinks p x)).re) : A = B := by
  have hD : ∀ x : Eff p, (APFTarget.tr ((A - B) * effOf APFOne.TubeForm.tubeFormLinks p x)).re = 0 := by
    intro x; rw [APFSib.Tomography.tr_sub, Complex.sub_re, h x, sub_self]
  have hH : ∀ i j, (A - B) j i = star ((A - B) i j) := by
    intro i j; simp only [Matrix.sub_apply, star_sub, hA i j, hB i j]
  obtain ⟨x4, he⟩ := an_effect_with_real_off_corner p
  have h1 := hD ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, true⟩}⟩
  have h2 := hD ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, false⟩}⟩
  have h3 := hD ⟨⟨[.tick 0], APFSib.Tomography.nm_x⟩, {⟨⟨_, mem_x_at p⟩, true⟩}⟩
  rw [eff_with_at] at h1
  rw [eff_against_at] at h2
  rw [eff_one_tick_at] at h3
  exact sub_eq_zero.mp (four_separate_hermitian_ne _ _ hH ((effects_pos APFOne.TubeForm.tubeFormLinks p x4).1.1 0 1) he h1 h2 h3 (hD x4))

/-- Under the tube form, at every place, two states of the bridge that every effect weighs alike have one matrix. -/
theorem under_the_tube_form_at_every_place_two_states_weighed_alike_by_every_effect_have_one_matrix (p : V3)
    (s t : Mix) (h : ∀ x : Eff p, worldWeight APFOne.TubeForm.tubeFormLinks p s x = worldWeight APFOne.TubeForm.tubeFormLinks p t x) : rhoOf s = rhoOf t := by
  apply under_the_tube_form_at_every_place_two_hermitian_matrices_weighed_alike_by_every_effect_are_equal p _ _
    (states_density s).1.1 (states_density t).1.1
  intro x
  rw [← weight_trace, ← weight_trace]
  exact h x

/-- Under the tube form, at every place, the kronecker products of two effects of the bridge tell apart every two
hermitian four by four matrices. -/
theorem under_the_tube_form_at_every_place_products_of_two_effects_tell_apart_every_two_hermitian_four_by_four_matrices
    (p : V3) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : ∀ i j, A j i = star (A i j))
    (hB : ∀ i j, B j i = star (B i j))
    (h : ∀ x y : Eff p,
      (∑ i, (A * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks p x) (effOf APFOne.TubeForm.tubeFormLinks p y)) i i).re =
      (∑ i, (B * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks p x) (effOf APFOne.TubeForm.tubeFormLinks p y)) i i).re) : A = B := by
  set D := A - B with hDdef
  have hD : ∀ i j, D j i = star (D i j) := by
    intro i j; simp only [hDdef, Matrix.sub_apply, star_sub, hA i j, hB i j]
  have hD0 : ∀ x y : Eff p,
      (∑ i, (D * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks p x) (effOf APFOne.TubeForm.tubeFormLinks p y)) i i).re = 0 := by
    intro x y
    have := h x y
    simp only [hDdef, Matrix.sub_mul, Matrix.sub_apply, Finset.sum_sub_distrib, Complex.sub_re]
    linarith
  obtain ⟨x4, he4⟩ := an_effect_with_real_off_corner p
  have hE4 := (effects_pos APFOne.TubeForm.tubeFormLinks p x4).1.1 0 1
  have hM : ∀ y : Eff p,
      (Matrix.of (fun a c => APFTarget.tr (Matrix.of (fun b d => D (a, b) (c, d)) *
        effOf APFOne.TubeForm.tubeFormLinks p y)) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro y
    have hF := (effects_pos APFOne.TubeForm.tubeFormLinks p y).1.1
    apply four_separate_hermitian_ne _ _ (APFSib.Tomography.contraction_hermitian D hD _ hF) hE4 he4
    · have := hD0 ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, true⟩}⟩ y
      rw [APFSib.Tomography.trace_kron, eff_with_at] at this
      exact this
    · have := hD0 ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, false⟩}⟩ y
      rw [APFSib.Tomography.trace_kron, eff_against_at] at this
      exact this
    · have := hD0 ⟨⟨[.tick 0], APFSib.Tomography.nm_x⟩, {⟨⟨_, mem_x_at p⟩, true⟩}⟩ y
      rw [APFSib.Tomography.trace_kron, eff_one_tick_at] at this
      exact this
    · have := hD0 x4 y
      rw [APFSib.Tomography.trace_kron] at this
      exact this
  have hN : ∀ a c, (Matrix.of (fun b d => D (a, b) (c, d)) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro a c
    apply four_separate_all_ne _ _ hE4 he4
    · have := congrFun (congrFun (hM ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, true⟩}⟩) a) c
      rw [eff_with_at] at this
      simpa using this
    · have := congrFun (congrFun (hM ⟨⟨[], APFSib.Tomography.nm_nil⟩, {⟨⟨p, mem_nil_at p⟩, false⟩}⟩) a) c
      rw [eff_against_at] at this
      simpa using this
    · have := congrFun (congrFun (hM ⟨⟨[.tick 0], APFSib.Tomography.nm_x⟩, {⟨⟨_, mem_x_at p⟩, true⟩}⟩) a) c
      rw [eff_one_tick_at] at this
      simpa using this
    · have := congrFun (congrFun (hM x4) a) c
      simpa using this
  have hD00 : D = 0 := by
    funext i j
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    have := congrFun (congrFun (hN a c) b) d
    simpa using this
  exact sub_eq_zero.mp hD00

end APFSib.CountEverywhere
