/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_links_carrying_the_rings_algebra_a_loops_holonomy_is_conjugated_by_a_change_of_frame_its_trace_kept_and_on_two_rings_two_loops_need_not_commute_in_any_frame
title: Links carrying the rings' algebra: a loop's holonomy is conjugated by a change of frame and its trace kept;
 on two rings, two loops need not commute in any frame
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these" (Sib's list of 11:36, item 3: gauge beyond
 L(1), M15). The rings' algebra is row 752's, an end of record.
status: PROVED as matrix theorems; research under record 196, not yet carried. This is the corrected version;
 the first is at Closet f8812e4. It is a typed test, not a reading of the world:
 whether the world's links carry maps of the rings' algebra is put to the author.
statement: (1) After a change of frame, a path's holonomy is the old one with the start's frame before it and the
 end's frame undone after it. (2) So a loop's holonomy is conjugated by the frame at its place, and its trace is
 kept. (3) Two loops at a place commute after a change of frame exactly when they commuted before. (4) Links that
 are numbers times the identity (the abelian case: powers of i, as in rows 421 to 424) have loop holonomies kept
 outright by every change of frame, and any two of their loops commute. (5) On two rings, the knock of ring 0 done
 twice and the heading turn of rings 0 and 1 anticommute, so they do not commute. (6) The field twoLoops has two
 loops at place 0 that commute in no frame, so no change of frame makes its links numbers. (7) Every change of
 frame takes its values in the rings' algebra (row 752); a ring knock is invertible, and so is the heading turn
 on two rings. Added 12:31, after reading Paper 2, which reads the gauge group as automorphisms of the local
 algebra (conjugations), and checked here without relying on its supplements: (8) a number times the identity, as
 a frame or a link, conjugates every map to itself. (9) A correction to (6): as maps of the algebra, acting by
 conjugation, the knock done twice and the heading turn commute; their matrices only anticommute, so twoLoops's
 loops commute as maps of the algebra. (10) The knock done once and the heading turn: one order is no number times
 the other. (11) As maps of the algebra they do not commute (an explicit map tells them apart). (12, 13) The field
 oneKnockLoops: in every frame its two loops are not proportional, and as maps of the algebra they do not
 commute.
note: A norm is not touched: whether the frames are all invertible maps or only those keeping a norm is not asked
 here, and no norm is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_LinksCarryingMapsOfTheRingsAlgebraAChangeOfFrameAtEachPlaceAPathsHolonomyAndAFieldWithTwoLoopsOnTwoRings
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Theorems.Thm_APFSib_under_record_144_the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice_so_the_ring_knocks_and_heading_turns_generate_every_complex_map

set_option autoImplicit false

namespace APFSib.GaugeBeyondU1

open APFOccupant.RingWords APFSib.HeadingTurn Matrix

variable {V : Type} {n : ℕ}

/-- 1. After a change of frame, a path's holonomy is the old one with the start's frame before it and the end's
frame undone after it. -/
theorem a_paths_holonomy_after_a_change_of_frame (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ) (L : Links V n)
    (l : List V) : ∀ a : V,
      hol (reframe g L) a l = (g a).val * hol L a l * ((g (endOf a l))⁻¹).val := by
  induction l with
  | nil => intro a; simp [hol, endOf]
  | cons b l ih =>
    intro a
    rw [hol, hol, endOf, ih, reframe]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- 2. A loop's holonomy is conjugated by the frame at its place, and its trace is kept. -/
theorem a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept
    (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ) (L : Links V n) (a : V) (l : List V) (hl : endOf a l = a) :
    hol (reframe g L) a l = (g a).val * hol L a l * ((g a)⁻¹).val ∧
      Matrix.trace (hol (reframe g L) a l) = Matrix.trace (hol L a l) := by
  have h := a_paths_holonomy_after_a_change_of_frame g L l a
  rw [hl] at h
  refine ⟨h, ?_⟩
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem conjugating_by_a_unit_tells_maps_apart (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    u.val * X * (u⁻¹).val = u.val * Y * (u⁻¹).val ↔ X = Y := by
  constructor
  · intro h
    have h' := congrArg (fun M => (u⁻¹).val * M * u.val) h
    simpa [mul_assoc] using h'
  · rintro rfl; rfl

/-- 3. Two loops at a place commute after a change of frame exactly when they commuted before. -/
theorem two_loops_commute_after_a_change_of_frame_exactly_when_they_did (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (L : Links V n) (a : V) (l m : List V) (hl : endOf a l = a) (hm : endOf a m = a) :
    hol (reframe g L) a l * hol (reframe g L) a m = hol (reframe g L) a m * hol (reframe g L) a l ↔
      hol L a l * hol L a m = hol L a m * hol L a l := by
  rw [(a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g L a l hl).1,
    (a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g L a m hm).1]
  have e : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      ((g a).val * X * ((g a)⁻¹).val) * ((g a).val * Y * ((g a)⁻¹).val) = (g a).val * (X * Y) * ((g a)⁻¹).val := by
    intro X Y; simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [e, e, conjugating_by_a_unit_tells_maps_apart]

theorem the_holonomy_of_links_that_are_numbers_is_a_number (L : Links V n) (c : V → V → ℂ)
    (hU : ∀ x y, L x y = c x y • (1 : Matrix (Fin n) (Fin n) ℂ)) (l : List V) :
    ∀ a : V, ∃ s : ℂ, hol L a l = s • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction l with
  | nil => intro a; exact ⟨1, by simp [hol]⟩
  | cons b l ih =>
    intro a
    obtain ⟨s, hs⟩ := ih b
    exact ⟨c a b * s, by rw [hol, hs, hU, smul_mul_smul_comm, one_mul]⟩

/-- 4. Links that are numbers times the identity (the abelian case) have loop holonomies kept outright by every
change of frame, and any two of their loops commute. -/
theorem links_that_are_numbers_have_loop_holonomies_kept_by_every_change_of_frame_and_their_loops_commute
    (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ) (L : Links V n) (c : V → V → ℂ)
    (hU : ∀ x y, L x y = c x y • (1 : Matrix (Fin n) (Fin n) ℂ)) (a : V) (l m : List V) (hl : endOf a l = a) :
    hol (reframe g L) a l = hol L a l ∧ hol L a l * hol L a m = hol L a m * hol L a l := by
  obtain ⟨s, hs⟩ := the_holonomy_of_links_that_are_numbers_is_a_number L c hU l a
  obtain ⟨t, ht⟩ := the_holonomy_of_links_that_are_numbers_is_a_number L c hU m a
  refine ⟨?_, ?_⟩
  · rw [(a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g L a l hl).1, hs,
      mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  · rw [hs, ht, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_comm s t]

/-- 5. On two rings, the knock of ring 0 done twice and the heading turn of rings 0 and 1 anticommute. -/
theorem on_two_rings_the_knock_twice_and_the_heading_turn_anticommute :
    D (n := 2) 0 ^ 2 * headTurn 0 1 = -(headTurn 0 1 * D (n := 2) 0 ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, headTurn, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Function.update_apply, diagonal]

theorem on_two_rings_the_knock_twice_and_the_heading_turn_do_not_commute :
    D (n := 2) 0 ^ 2 * headTurn 0 1 ≠ headTurn 0 1 * D (n := 2) 0 ^ 2 := by
  rw [on_two_rings_the_knock_twice_and_the_heading_turn_anticommute]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [D, headTurn, pow_two, Matrix.mul_apply, Function.update_apply, diagonal] at h01
  norm_num at h01

theorem the_two_loops_of_twoLoops :
    hol twoLoops 0 [1, 0] = D (n := 2) 0 ^ 2 ∧ hol twoLoops 0 [2, 0] = headTurn 0 1 ∧
      endOf (0 : Fin 3) [1, 0] = 0 ∧ endOf (0 : Fin 3) [2, 0] = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [hol, twoLoops]

/-- 6. The field `twoLoops` has two loops at place 0 that commute in no frame. -/
theorem twoLoops_has_two_loops_that_commute_in_no_frame (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    hol (reframe g twoLoops) 0 [1, 0] * hol (reframe g twoLoops) 0 [2, 0] ≠
      hol (reframe g twoLoops) 0 [2, 0] * hol (reframe g twoLoops) 0 [1, 0] := by
  obtain ⟨h1, h2, e1, e2⟩ := the_two_loops_of_twoLoops
  rw [Ne, two_loops_commute_after_a_change_of_frame_exactly_when_they_did g twoLoops 0 _ _ e1 e2, h1, h2]
  exact on_two_rings_the_knock_twice_and_the_heading_turn_do_not_commute

/-- 6'. So no change of frame makes the links of `twoLoops` numbers. -/
theorem no_change_of_frame_makes_the_links_of_twoLoops_numbers (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    ¬ ∃ c : Fin 3 → Fin 3 → ℂ, ∀ x y, reframe g twoLoops x y = c x y • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨c, hc⟩
  apply twoLoops_has_two_loops_that_commute_in_no_frame g
  exact (links_that_are_numbers_have_loop_holonomies_kept_by_every_change_of_frame_and_their_loops_commute
    (fun _ => 1) (reframe g twoLoops) c hc 0 [1, 0] [2, 0] rfl).2

/-- 7. Every change of frame takes its values in the rings' algebra (row 752). -/
theorem every_change_of_frame_lies_in_the_rings_algebra (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ) (x : V) :
    (g x : Matrix (Fin n) (Fin n) ℂ) ∈ HGen n := by
  rw [APFSib.HeadingTurn.the_knocks_and_heading_turns_generate_every_complex_map]
  exact Algebra.mem_top

/-- 7'. A ring knock is invertible: knocking the ring back three times undoes it. -/
theorem a_ring_knock_is_invertible (k : Fin n) : IsUnit (D (n := n) k) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.isUnit_det_of_right_inverse (B := diagonal (Function.update 1 k (-Complex.I))) ?_)
  rw [D, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- 7''. On two rings the heading turn is invertible: its inverse is the turn the other way. -/
theorem on_two_rings_the_heading_turn_is_invertible : IsUnit (headTurn (n := 2) 0 1) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := -headTurn (n := 2) 0 1) ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [headTurn, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Double-checked after reading Paper 2 (14 Dec, 12:31): the maps of the rings' algebra, not only the matrices -/

/-- 8. A number times the identity, as a frame or a link, does nothing to the rings' algebra: conjugating by it
gives back every map. -/
theorem conjugating_by_a_number_does_nothing (c : ℂ) (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * M * (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) = M := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem the_knock_twice_undoes_itself : D (n := 2) 0 ^ 2 * D (n := 2) 0 ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, pow_two, Matrix.mul_apply, Function.update_apply, diagonal]

theorem the_heading_turn_and_its_reverse_undo_each_other :
    headTurn (n := 2) 0 1 * (-headTurn 0 1) = 1 ∧ (-headTurn (n := 2) 0 1) * headTurn 0 1 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [headTurn, Matrix.mul_apply, Fin.sum_univ_two]

theorem the_knock_and_its_reverse_undo_each_other :
    D (n := 2) 0 * knockBack 0 = 1 ∧ knockBack (n := 2) 0 * D 0 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [D, knockBack, Matrix.mul_apply, Function.update_apply, diagonal]

/-- 9. **A correction to statement 6.** As maps of the rings' algebra (each acting by conjugation), the knock of
ring 0 done twice and the heading turn commute: their matrices only anticommute. So `twoLoops`'s two loops do
commute as maps of the algebra. -/
theorem as_maps_of_the_rings_algebra_the_knock_twice_and_the_heading_turn_commute
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    D 0 ^ 2 * (headTurn 0 1 * M * (-headTurn 0 1)) * D 0 ^ 2 =
      headTurn 0 1 * (D 0 ^ 2 * M * D 0 ^ 2) * (-headTurn 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, headTurn, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Function.update_apply, diagonal]

/-- 10. The knock of ring 0 done once and the heading turn: one order is no number times the other. -/
theorem the_knock_once_and_the_heading_turn_are_not_proportional (c : ℂ) :
    D (n := 2) 0 * headTurn 0 1 ≠ c • (headTurn 0 1 * D (n := 2) 0) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [D, headTurn, Matrix.mul_apply, Fin.sum_univ_two, Function.update_apply, diagonal] at h01 h10
  rw [← h01, Complex.I_mul_I] at h10
  norm_num at h10

/-- 11. As maps of the rings' algebra, the knock once and the heading turn do not commute: on the unit from ring 1
to ring 0, one order gives i times the unit from ring 0 to ring 1, the other minus i times it. -/
theorem as_maps_of_the_rings_algebra_the_knock_once_and_the_heading_turn_do_not_commute :
    D 0 * (headTurn 0 1 * single 0 1 (1 : ℂ) * (-headTurn 0 1)) * knockBack 0 ≠
      headTurn 0 1 * (D 0 * single 0 1 (1 : ℂ) * knockBack 0) * (-headTurn (n := 2) 0 1) := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [D, knockBack, headTurn, Matrix.mul_apply, Fin.sum_univ_two, Function.update_apply, diagonal,
    single_apply] at h10
  have := congrArg Complex.im h10
  norm_num at this

theorem conjugating_by_a_unit_keeps_products (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (u.val * X * (u⁻¹).val) * (u.val * Y * (u⁻¹).val) = u.val * (X * Y) * (u⁻¹).val := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem the_two_loops_of_oneKnockLoops :
    hol oneKnockLoops 0 [1, 0] = D (n := 2) 0 ∧ hol oneKnockLoops 0 [2, 0] = headTurn 0 1 ∧
      endOf (0 : Fin 3) [1, 0] = 0 ∧ endOf (0 : Fin 3) [2, 0] = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [hol, oneKnockLoops]

/-- 12. In every frame, `oneKnockLoops`'s two loops at place 0: one order of their holonomies is no number times
the other. -/
theorem oneKnockLoops_two_loops_are_not_proportional_in_any_frame (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (c : ℂ) :
    hol (reframe g oneKnockLoops) 0 [1, 0] * hol (reframe g oneKnockLoops) 0 [2, 0] ≠
      c • (hol (reframe g oneKnockLoops) 0 [2, 0] * hol (reframe g oneKnockLoops) 0 [1, 0]) := by
  obtain ⟨h1, h2, e1, e2⟩ := the_two_loops_of_oneKnockLoops
  rw [(a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g _ 0 _ e1).1,
    (a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g _ 0 _ e2).1, h1, h2,
    conjugating_by_a_unit_keeps_products, conjugating_by_a_unit_keeps_products]
  intro h
  rw [← smul_mul_assoc, ← mul_smul_comm, conjugating_by_a_unit_tells_maps_apart] at h
  exact the_knock_once_and_the_heading_turn_are_not_proportional c h

/-- 13. In every frame, `oneKnockLoops`'s two loops at place 0, taken as maps of the rings' algebra (each acting
by conjugation with its reverse), do not commute. -/
theorem oneKnockLoops_two_loops_as_maps_commute_in_no_frame (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    hol (reframe g oneKnockLoops) 0 [1, 0] * ((g 0).val * knockBack 0 * ((g 0)⁻¹).val) = 1 ∧
    hol (reframe g oneKnockLoops) 0 [2, 0] * ((g 0).val * (-headTurn 0 1) * ((g 0)⁻¹).val) = 1 ∧
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      hol (reframe g oneKnockLoops) 0 [1, 0] *
          (hol (reframe g oneKnockLoops) 0 [2, 0] * M * ((g 0).val * (-headTurn 0 1) * ((g 0)⁻¹).val)) *
          ((g 0).val * knockBack 0 * ((g 0)⁻¹).val) ≠
        hol (reframe g oneKnockLoops) 0 [2, 0] *
          (hol (reframe g oneKnockLoops) 0 [1, 0] * M * ((g 0).val * knockBack 0 * ((g 0)⁻¹).val)) *
          ((g 0).val * (-headTurn 0 1) * ((g 0)⁻¹).val) := by
  obtain ⟨h1, h2, e1, e2⟩ := the_two_loops_of_oneKnockLoops
  rw [(a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g _ 0 _ e1).1,
    (a_loops_holonomy_is_conjugated_by_a_change_of_frame_and_its_trace_kept g _ 0 _ e2).1, h1, h2]
  refine ⟨?_, ?_, (g 0).val * single 0 1 (1 : ℂ) * ((g 0)⁻¹).val, ?_⟩
  · rw [conjugating_by_a_unit_keeps_products, the_knock_and_its_reverse_undo_each_other.1, mul_one,
      Units.mul_inv]
  · rw [conjugating_by_a_unit_keeps_products, the_heading_turn_and_its_reverse_undo_each_other.1, mul_one,
      Units.mul_inv]
  · simp only [conjugating_by_a_unit_keeps_products]
    rw [Ne, conjugating_by_a_unit_tells_maps_apart]
    exact as_maps_of_the_rings_algebra_the_knock_once_and_the_heading_turn_do_not_commute

end APFSib.GaugeBeyondU1
