/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_through_one_flat_helper_two_read_meetings_with_a_quarter_word_success_between_are_CZ_on_the_two_numbers_met_up_to_a_turn_of_each_and_one_meeting_read_out_is_a_turn_of_one
title: Through one flat helper, two read meetings with a quarter-word success between are CZ on the two numbers
 met, up to a turn of each; and one meeting read out is a turn of one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 06:18 Pacific: "Proceed", to this seat's scoping of 2026-11-30 21:11. Row 185
 (onWay4, meetK4, onWay4_zero to onWay4_three, kron_mulG); row 184 (met); row 202 (flatRes_of, flat_orth_cross);
 row 218 (onWay4_mul, onWay4_sum).
status: PROVED. It is algebra on the four numbers' sixteen corners; it asks nothing of any world.
statement: in words. Number 3 is the helper; u and v are any numbers other than 3.
 1. (w4_ext, onWay4_diagonal, onWay4_comm, onWay4_smul, meetK4_symm, meetK4_split, helper_past) A diagonal map on
    one number is diagonal on the corners; maps on two different numbers commute; and a meeting read, of a number
    with the helper, is the sum over the helper's side of that side's mark on the helper and, on the number, the
    mark of the side the record pairs with it.
 2. (sandwich1, sandwich2, through_one_helper) Let the helper come in holding f, meet u (read, record r1), have
    the map G, meet v (read, record r2), and be read by the row ρ. Then u and v have had the diagonal map whose
    entry at their sides x and b is ρ (met r2 b) · G (met r2 b) (met r1 x) · f (met r1 x), and the helper has
    gone from its old row to its new corner.
 3. (through_one_flat_helper_is_CZ) If f and ρ have entries of one size and G is flat with orthogonal columns (as
    every quarter-word success is, row 202), that diagonal map is a multiple of a turn of u, a turn of v, and CZ on
    u and v: on every pair of records, and whatever unit axis the helper is read on.
 4. (one_meeting_read_out, one_meeting_read_out_is_a_turn) If the helper meets u only and is then read by a row
    whose entries, with f's, have one size, u has had a multiple of a turn, and nothing else.
 5. (row_after, one_meeting_then_a_map_read_out) If the helper has a map G between that meeting and its reading,
    the same holds of the row passed through G.
 6. (quarter_point, a_row_on_an_axis_a_quarter_from_a_flat_maps_column_is_flat_through_it) If G is flat with
    orthogonal columns and the axis times the ratio of G's first column has square minus one, the row on that
    axis, on either side, passed through G has entries of one size, not nought. So such a reading is item 4's.
 7. (a_flat_row_through_a_straight_or_crossed_map_of_one_size_is_flat) If G is nought off its diagonal, or nought
    on it, with its other two entries of one size, every row with entries of one size passed through G has
    entries of one size, not nought. So after such a map a reading on any unit axis is item 4's.
note: Item 3 is the gate that spends one helper: once the helper has met both numbers, no reading of it fails.
 Item 4 is what undoes a try whose helper did not reach v; items 5 and 6 say when it can still be used after the
 helper has had a flat map: when the axis where the helper stands is a quarter from the map's column. Item 7 says
 it can always be used after a straight or crossed map, as a run with no net quarter turn leaves. Nothing here
 says the helper reaches v, or that such an axis is at hand; those are the world's, and not typed here. The scoping
 of 21:11 put the gate in the held world, with a reading a quarter turn off its axis; read meetings do it on any
 unit axis, and so in both worlds. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_CZOnTwoOfTheFourNumbersTheOtherTwoLeftAsTheyWere
import Theorems.Thm_APFSib_a_labelled_trees_effect_on_the_joint_is_its_full_effect_between_the_helpers_start_a_graft_sums_the_follow_ons_over_the_first_trees_leaves_and_a_yes_no_tree_runs_on_one_number
import Theorems.Thm_APFSib_two_flat_numbers_met_then_a_quarter_word_success_on_the_second_make_a_flat_resource_and_every_quarter_word_success_is_flat_with_orthogonal_columns

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.ResWorld APFSib.ResWorldThm APFSib.LabelTreeThm APFSib.MakeResThm
  APFSib.OneHelper

namespace APFSib.OneHelperThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- Two corners of the four numbers with the same four sides are one corner. -/
theorem w4_ext (x y : W4) (h : ∀ k : Fin 4, side4 k x = side4 k y) : x = y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  have h0 : a = a' := h 0
  have h1 : b = b' := h 1
  have h2 : c = c' := h 2
  have h3 : d = d' := h 3
  rw [h0, h1, h2, h3]

/-- A diagonal map on one number is the diagonal map on the corners that reads that number's side. -/
theorem onWay4_diagonal (i : Fin 4) (g : Fin 2 → ℂ) :
    onWay4 i (Matrix.diagonal g) = Matrix.diagonal fun w => g (side4 i w) := by
  ext x y
  simp only [onWay4, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases hi : side4 i x = side4 i y
    · have hn : ¬ ∀ k : Fin 4, k ≠ i → side4 k x = side4 k y := fun hk => hxy (w4_ext x y (fun k => by
        by_cases hki : k = i
        · rw [hki]
          exact hi
        · exact hk k hki))
      rw [if_neg hn, mul_zero]
    · rw [if_neg hi, zero_mul]

/-- Maps on two different numbers commute. -/
theorem onWay4_comm (i j : Fin 4) (hij : i ≠ j) (X Y : M2') :
    onWay4 i X * onWay4 j Y = onWay4 j Y * onWay4 i X := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, onWay4_zero, onWay4_one, onWay4_two, onWay4_three,
        kron_mulG, Matrix.one_mul, Matrix.mul_one]

theorem onWay4_smul (i : Fin 4) (c : ℂ) (X : M2') : onWay4 i (c • X) = c • onWay4 i X := by
  ext x y
  simp only [onWay4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem meetK4_symm (i j : Fin 4) (r : Bool) : meetK4 i j r = meetK4 j i r := by
  unfold meetK4
  congr 1
  funext x
  simp only [eq_comm]

/-- A meeting read, of a number with the helper, is the sum over the helper's side of that side's mark on the
helper and, on the number, the mark of the side the record pairs with it. -/
theorem meetK4_split (u : Fin 4) (r : Bool) :
    meetK4 u 3 r = ∑ h : Fin 2, onWay4 u (Matrix.diagonal fun s => if s = met r h then (1 : ℂ) else 0) *
      onWay4 3 (Matrix.diagonal fun s => if s = h then (1 : ℂ) else 0) := by
  simp only [onWay4_diagonal, Matrix.diagonal_mul_diagonal, Fin.sum_univ_two, Matrix.diagonal_add, meetK4]
  congr 1
  funext w
  generalize side4 u w = a
  generalize side4 3 w = b
  fin_cases a <;> fin_cases b <;> cases r <;> simp [met]

/-- On one number: a row read after one side's mark, a map, another side's mark and a column is that entry's
multiple of the column beside the row. -/
theorem sandwich2 (y ρ f e : Fin 2 → ℂ) (G : M2') (h1 h2 : Fin 2) :
    Matrix.vecMulVec y ρ * (Matrix.diagonal fun s => if s = h2 then (1 : ℂ) else 0) * G *
      (Matrix.diagonal fun s => if s = h1 then (1 : ℂ) else 0) * Matrix.vecMulVec f e =
    (ρ h2 * G h2 h1 * f h1) • Matrix.vecMulVec y e := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases h1 <;> fin_cases h2 <;> simp <;> ring

/-- On one number: a row read after one side's mark and a column is that side's multiple of the column beside the
row. -/
theorem sandwich1 (y ρ f e : Fin 2 → ℂ) (h : Fin 2) :
    Matrix.vecMulVec y ρ * (Matrix.diagonal fun s => if s = h then (1 : ℂ) else 0) * Matrix.vecMulVec f e =
    (ρ h * f h) • Matrix.vecMulVec y e := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases h <;> simp <;> ring

/-- The helper's maps pass the maps on the two numbers it meets. -/
theorem helper_past (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) (A C Y D2 G D1 F : M2') :
    onWay4 3 Y * (onWay4 v A * onWay4 3 D2) * onWay4 3 G * (onWay4 u C * onWay4 3 D1) * onWay4 3 F =
      onWay4 v A * onWay4 u C * onWay4 3 (Y * D2 * G * D1 * F) := by
  have c1 : ∀ X : M2', onWay4 3 X * onWay4 v A = onWay4 v A * onWay4 3 X :=
    fun X => onWay4_comm 3 v (Ne.symm hv) X A
  have c2 : ∀ X : M2', onWay4 3 X * onWay4 u C = onWay4 u C * onWay4 3 X :=
    fun X => onWay4_comm 3 u (Ne.symm hu) X C
  have s1 : onWay4 3 Y * (onWay4 v A * onWay4 3 D2) = onWay4 v A * onWay4 3 (Y * D2) := by
    rw [← Matrix.mul_assoc, c1, Matrix.mul_assoc, onWay4_mul]
  have s2 : onWay4 3 (Y * D2) * onWay4 3 G * (onWay4 u C * onWay4 3 D1) =
      onWay4 u C * onWay4 3 (Y * D2 * G * D1) := by
    rw [onWay4_mul, ← Matrix.mul_assoc, c2, Matrix.mul_assoc, onWay4_mul]
  rw [s1, Matrix.mul_assoc (onWay4 v A), Matrix.mul_assoc (onWay4 v A), s2, Matrix.mul_assoc (onWay4 v A),
    Matrix.mul_assoc (onWay4 u C), onWay4_mul, ← Matrix.mul_assoc]

/-- **Through one helper.** The helper comes in holding `f`, meets `u` (read, record `r1`), has the map `G`, meets
`v` (read, record `r2`), and is read by the row `ρ`. Then `u` and `v` have had the diagonal map whose entry at
their sides `x` and `b` is ρ (met r2 b) · G (met r2 b) (met r1 x) · f (met r1 x). -/
theorem through_one_helper (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) (r1 r2 : Bool) (y ρ f e : Fin 2 → ℂ)
    (G : M2') :
    onWay4 3 (Matrix.vecMulVec y ρ) * meetK4 v 3 r2 * onWay4 3 G * meetK4 u 3 r1 *
        onWay4 3 (Matrix.vecMulVec f e) =
      (Matrix.diagonal fun w : W4 => ρ (met r2 (side4 v w)) * G (met r2 (side4 v w)) (met r1 (side4 u w)) *
        f (met r1 (side4 u w))) * onWay4 3 (Matrix.vecMulVec y e) := by
  rw [meetK4_split v r2, meetK4_split u r1]
  simp only [Matrix.mul_sum, Matrix.sum_mul, helper_past u v hu hv, sandwich2, onWay4_smul, Matrix.mul_smul]
  simp only [Fin.sum_univ_two, onWay4_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.add_mul,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  congr 1
  funext w
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize side4 u w = a
  generalize side4 v w = b
  fin_cases a <;> fin_cases b <;> cases r1 <;> cases r2 <;> simp [met]

/-- **Through one flat helper is CZ.** If what the helper holds and the row it is read by have entries of one size,
and the map between the meetings is flat with orthogonal columns, the two numbers met have had a multiple of a turn
of each and CZ, on every pair of records. The multiple's size is the product of the three sizes. -/
theorem through_one_flat_helper_is_CZ (u v : Fin 4) (r1 r2 : Bool) (ρ f : Fin 2 → ℂ) (G : M2')
    (hf : ‖f 1‖ = ‖f 0‖) (hf0 : f 0 ≠ 0) (hρ : ‖ρ 1‖ = ‖ρ 0‖) (hρ0 : ρ 0 ≠ 0)
    (hm : ∀ i j, ‖G i j‖ = ‖G 0 0‖) (h0 : G 0 0 ≠ 0)
    (ho : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0) :
    ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ), c ≠ 0 ∧ ‖c‖ = ‖ρ 0‖ * ‖G 0 0‖ * ‖f 0‖ ∧ (∀ x, ‖g1 x‖ = 1) ∧
      (∀ x, ‖g2 x‖ = 1) ∧
      (Matrix.diagonal fun w : W4 => ρ (met r2 (side4 v w)) * G (met r2 (side4 v w)) (met r1 (side4 u w)) *
        f (met r1 (side4 u w))) =
      c • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v) := by
  have hx := flat_orth_cross G hm h0 ho
  have nf : ∀ a, ‖f a‖ = ‖f 0‖ := fun a => by
    fin_cases a
    · rfl
    · exact hf
  have nρ : ∀ a, ‖ρ a‖ = ‖ρ 0‖ := fun a => by
    fin_cases a
    · rfl
    · exact hρ
  have zf : ∀ a, f a ≠ 0 := fun a h => by
    have := nf a; rw [h, norm_zero] at this; exact hf0 (norm_eq_zero.mp this.symm)
  have zρ : ∀ a, ρ a ≠ 0 := fun a h => by
    have := nρ a; rw [h, norm_zero] at this; exact hρ0 (norm_eq_zero.mp this.symm)
  have zG : ∀ i j, G i j ≠ 0 := fun i j h => by
    have := hm i j; rw [h, norm_zero] at this; exact h0 (norm_eq_zero.mp this.symm)
  have nψ : ∀ x b : Fin 2, ‖ρ (met r2 b) * G (met r2 b) (met r1 x) * f (met r1 x)‖ = ‖ρ 0‖ * ‖G 0 0‖ * ‖f 0‖ :=
    fun x b => by rw [norm_mul, norm_mul, nρ, hm, nf]
  obtain ⟨c', h1, h2, hc', hh1, hh2, hψ⟩ := flatRes_of
    (fun ab : Fin 2 × Fin 2 => ρ (met r2 ab.2) * G (met r2 ab.2) (met r1 ab.1) * f (met r1 ab.1))
    (mul_ne_zero (mul_ne_zero (zρ _) (zG _ _)) (zf _))
    (fun ab => (nψ ab.1 ab.2).trans (nψ 0 0).symm)
    (by cases r1 <;> cases r2 <;> simp [met] <;> linear_combination (ρ 0 * ρ 1 * f 0 * f 1) * hx)
  have key : ∀ x b : Fin 2,
      ρ (met r2 b) * G (met r2 b) (met r1 x) * f (met r1 x) = c' * flatRes h1 h2 (x, b) := fun x b => by
    have := congrFun hψ (x, b)
    simpa using this
  refine ⟨c' / 2, h1, h2, div_ne_zero hc' two_ne_zero, ?_, hh1, hh2, ?_⟩
  · have e := congrArg norm (key 0 0)
    rw [nψ 0 0] at e
    rw [e]
    simp [flatRes, hh1, hh2]
    ring
  · simp only [onWay4_diagonal, czOn, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, key, flatRes]
    ring

/-- **One meeting read out.** The helper comes in holding `f`, meets `u` (read, record `r1`), and is read by the row
`ρ`. Then `u` has had the diagonal map whose entry at its side `x` is ρ (met r1 x) · f (met r1 x). -/
theorem one_meeting_read_out (u : Fin 4) (hu : u ≠ 3) (r1 : Bool) (y ρ f e : Fin 2 → ℂ) :
    onWay4 3 (Matrix.vecMulVec y ρ) * meetK4 u 3 r1 * onWay4 3 (Matrix.vecMulVec f e) =
      (Matrix.diagonal fun w : W4 => ρ (met r1 (side4 u w)) * f (met r1 (side4 u w))) *
        onWay4 3 (Matrix.vecMulVec y e) := by
  have t : ∀ C D : M2', onWay4 3 (Matrix.vecMulVec y ρ) * (onWay4 u C * onWay4 3 D) *
      onWay4 3 (Matrix.vecMulVec f e) = onWay4 u C * onWay4 3 (Matrix.vecMulVec y ρ * D * Matrix.vecMulVec f e) := by
    intro C D
    rw [← Matrix.mul_assoc, onWay4_comm 3 u (Ne.symm hu), Matrix.mul_assoc, Matrix.mul_assoc, onWay4_mul, onWay4_mul,
      Matrix.mul_assoc]
  rw [meetK4_split u r1]
  simp only [Matrix.mul_sum, Matrix.sum_mul, t, sandwich1, onWay4_smul, Matrix.mul_smul]
  simp only [Fin.sum_univ_two, onWay4_diagonal, ← Matrix.smul_mul, ← Matrix.add_mul,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  congr 1
  funext w
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize side4 u w = a
  fin_cases a <;> cases r1 <;> simp [met]

/-- **One meeting read out is a turn.** If the products of the row's and the held column's entries have one size,
that diagonal map is a multiple of a turn of the number met. -/
theorem one_meeting_read_out_is_a_turn (u : Fin 4) (r1 : Bool) (ρ f : Fin 2 → ℂ)
    (hs : ‖ρ 1 * f 1‖ = ‖ρ 0 * f 0‖) (h0 : ρ 0 * f 0 ≠ 0) :
    ∃ (c : ℂ) (g : Fin 2 → ℂ), c ≠ 0 ∧ ‖c‖ = ‖ρ 0 * f 0‖ ∧ (∀ x, ‖g x‖ = 1) ∧
      (Matrix.diagonal fun w : W4 => ρ (met r1 (side4 u w)) * f (met r1 (side4 u w))) =
        c • onWay4 u (Matrix.diagonal g) := by
  have h1 : ρ 1 * f 1 ≠ 0 := fun h => by
    rw [h, norm_zero] at hs; exact h0 (norm_eq_zero.mp hs.symm)
  have hn0 : ‖ρ 0 * f 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  cases r1
  · refine ⟨ρ 1 * f 1, ![1, (ρ 0 * f 0) / (ρ 1 * f 1)], h1, hs, ?_, ?_⟩
    · intro x
      fin_cases x
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div, hs]
        exact div_self hn0
    · rw [onWay4_diagonal, ← Matrix.diagonal_smul]
      congr 1
      funext w
      simp only [Pi.smul_apply, smul_eq_mul]
      generalize side4 u w = a
      fin_cases a
      · simp [met]
      · have a1 := left_ne_zero_of_mul h1
        have b1 := right_ne_zero_of_mul h1
        simp [met]
        field_simp
  · refine ⟨ρ 0 * f 0, ![1, (ρ 1 * f 1) / (ρ 0 * f 0)], h0, rfl, ?_, ?_⟩
    · intro x
      fin_cases x
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div, hs]
        exact div_self hn0
    · rw [onWay4_diagonal, ← Matrix.diagonal_smul]
      congr 1
      funext w
      simp only [Pi.smul_apply, smul_eq_mul]
      generalize side4 u w = a
      fin_cases a
      · simp [met]
      · have a0 := left_ne_zero_of_mul h0
        have b0 := right_ne_zero_of_mul h0
        simp [met]
        field_simp

/-- A row read after a map is the row passed through the map. -/
theorem row_after (y ρ : Fin 2 → ℂ) (G : M2') :
    Matrix.vecMulVec y ρ * G = Matrix.vecMulVec y (ρ ᵥ* G) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- **One meeting, a map, read out.** The helper comes in holding `f`, meets `u` (read, record `r1`), has the map
`G`, and is read by the row `ρ`: `u` has had the diagonal map of the row passed through `G`. -/
theorem one_meeting_then_a_map_read_out (u : Fin 4) (hu : u ≠ 3) (r1 : Bool) (y ρ f e : Fin 2 → ℂ) (G : M2') :
    onWay4 3 (Matrix.vecMulVec y ρ) * onWay4 3 G * meetK4 u 3 r1 * onWay4 3 (Matrix.vecMulVec f e) =
      (Matrix.diagonal fun w : W4 => (ρ ᵥ* G) (met r1 (side4 u w)) * f (met r1 (side4 u w))) *
        onWay4 3 (Matrix.vecMulVec y e) := by
  rw [onWay4_mul, row_after]
  exact one_meeting_read_out u hu r1 y (ρ ᵥ* G) f e

/-- A number whose square is minus one is as far from one as from minus one, and is not minus one. -/
theorem quarter_point (z : ℂ) (hz : z ^ 2 = -1) : ‖1 - z‖ = ‖1 + z‖ ∧ 1 + z ≠ 0 := by
  have h : (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz - Complex.I_sq
  rcases mul_eq_zero.mp h with h1 | h1
  · have e : z = Complex.I := by linear_combination h1
    subst e
    refine ⟨?_, fun h => ?_⟩
    · rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp [Complex.normSq_apply]
    · have := congrArg Complex.re h
      simp at this
  · have e : z = -Complex.I := by linear_combination h1
    subst e
    refine ⟨?_, fun h => ?_⟩
    · rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp [Complex.normSq_apply]
    · have := congrArg Complex.re h
      simp at this

/-- **A reading that tells nothing.** Let `G` be flat with orthogonal columns, and let the axis `v` times the ratio
of `G`'s first column have square minus one. Then the row on that axis, on either side, passed through `G`, has
entries of one size, and they are not nought. -/
theorem a_row_on_an_axis_a_quarter_from_a_flat_maps_column_is_flat_through_it (G : M2')
    (hm : ∀ i j, ‖G i j‖ = ‖G 0 0‖) (h0 : G 0 0 ≠ 0)
    (ho : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0) (v : ℂ) (hv : (v * (G 1 0 / G 0 0)) ^ 2 = -1)
    (m : Bool) :
    ‖(rowAxis m v ᵥ* G) 1‖ = ‖(rowAxis m v ᵥ* G) 0‖ ∧ (rowAxis m v ᵥ* G) 0 ≠ 0 := by
  have hx := flat_orth_cross G hm h0 ho
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  have e10 : G 1 0 = G 1 0 / G 0 0 * G 0 0 := by field_simp
  have e11 : G 1 1 = -(G 1 0 / G 0 0 * G 0 1) := by
    have : G 0 0 * G 1 1 = G 0 0 * (-(G 1 0 / G 0 0 * G 0 1)) := by
      rw [hx]
      field_simp
    exact mul_left_cancel₀ h0 this
  generalize G 1 0 / G 0 0 = b at e10 e11 hv
  have hs : ∃ s : ℂ, (s * b) ^ 2 = -1 ∧ ∀ a : Fin 2, rowAxis m v a = (if a = 0 then 1 else s) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    cases m
    · refine ⟨-v, ?_, fun a => ?_⟩
      · rw [← hv]
        ring
      · simp [rowAxis]
    · refine ⟨v, hv, fun a => ?_⟩
      simp [rowAxis]
  obtain ⟨s, hsb, hrow⟩ := hs
  obtain ⟨q1, q2⟩ := quarter_point (s * b) hsb
  have E0 : (rowAxis m v ᵥ* G) 0 = G 0 0 * (1 + s * b) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hrow]
    rw [e10]
    simp
    field_simp
  have E1 : (rowAxis m v ᵥ* G) 1 = G 0 1 * (1 - s * b) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hrow]
    rw [e11]
    simp
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [E0, E1, norm_div, norm_div, norm_mul, norm_mul, hm 0 1, q1]
  · rw [E0]
    exact div_ne_zero (mul_ne_zero h0 q2) h2

/-- **A reading after a straight or crossed map.** Let `G` be nought off its diagonal, or nought on it, its two
other entries of one size. Then a row with entries of one size, passed through `G`, has entries of one size, and
they are not nought. -/
theorem a_flat_row_through_a_straight_or_crossed_map_of_one_size_is_flat (G : M2') (ρ : Fin 2 → ℂ)
    (hρ : ‖ρ 1‖ = ‖ρ 0‖) (hρ0 : ρ 0 ≠ 0)
    (hG : (G 0 1 = 0 ∧ G 1 0 = 0 ∧ ‖G 1 1‖ = ‖G 0 0‖ ∧ G 0 0 ≠ 0) ∨
      (G 0 0 = 0 ∧ G 1 1 = 0 ∧ ‖G 1 0‖ = ‖G 0 1‖ ∧ G 0 1 ≠ 0)) :
    ‖(ρ ᵥ* G) 1‖ = ‖(ρ ᵥ* G) 0‖ ∧ (ρ ᵥ* G) 0 ≠ 0 := by
  have hρ1 : ρ 1 ≠ 0 := fun h => by
    rw [h, norm_zero] at hρ
    exact hρ0 (norm_eq_zero.mp hρ.symm)
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rcases hG with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · rw [a1, a2, mul_zero, mul_zero, zero_add, add_zero, norm_mul, norm_mul, hρ, a3]
    exact ⟨rfl, mul_ne_zero hρ0 a4⟩
  · have a5 : G 1 0 ≠ 0 := fun h => by
      rw [h, norm_zero] at a3
      exact a4 (norm_eq_zero.mp a3.symm)
    rw [a1, a2, mul_zero, mul_zero, zero_add, add_zero, norm_mul, norm_mul, hρ, a3]
    exact ⟨rfl, mul_ne_zero hρ1 a5⟩

end APFSib.OneHelperThm
