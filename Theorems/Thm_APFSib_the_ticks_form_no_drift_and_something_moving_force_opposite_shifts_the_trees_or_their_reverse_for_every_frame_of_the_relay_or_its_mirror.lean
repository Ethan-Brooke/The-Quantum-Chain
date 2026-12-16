/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_ticks_form_no_drift_and_something_moving_force_opposite_shifts_the_trees_or_their_reverse_for_every_frame_of_the_relay_or_its_mirror
title: The tick's form: no drift and something moving force opposite shifts, the tree's or their reverse, for every
 frame of the relay or its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:44 Pacific: "Keep pushing, let's close the rest of this". Sib 520's
 script, typed.
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. For every coin and every whole shifts s1, s2: twice the walk's moment along an axis is (s1 + s2) times the moves
    summed plus (s1 - s2) times the tree's moment along it (row 1645's momentX, momentY, momentZ). The tree's shifts,
    +1 and -1, give the tree's moments; opposite shifts s, -s give s times them.
 2. Every frame of the relay or of its mirror has a cube of trace not nought, tree's moments of trace nought, and
    tree's moments not nought.
 3. So for such a coin and any whole shifts, there is no drift exactly when the shifts cancel, s1 + s2 = 0; and with
    no drift something moves exactly when the shift is not nought.
 4. So for shifts of at most one place, no drift and something moving leave exactly the tree's shifts (+1, -1) and
    their reverse (-1, +1).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATicksShiftsTheWalksMomentForAnyShiftsAndAnyOrderOfAxesItsTraceNoDriftSomethingMovingAndEntriesOfLeastWeight
import Theorems.Thm_APFSib_the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_of_the_grid_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFOne.Coins APFSib.RelayFromRest

namespace APFSib.TickForm

theorem m2_eq_of_parts {A B : M2} (h1 : A.a = B.a) (h2 : A.b = B.b) (h3 : A.c = B.c) (h4 : A.d = B.d) : A = B := by
  cases A; cases B; simp only [M2.mk.injEq]; exact ⟨h1, h2, h3, h4⟩

/-- 1. Twice the moment along the first axis, for any shifts. -/
theorem twice_the_moment_along_the_first_axis_for_any_shifts (M : M2) (s1 s2 : ℤ) :
    mscal ⟨2, 0⟩ (momentS M s1 s2 0) = madd (mscal ⟨s1 + s2, 0⟩ (moment0 M)) (mscal ⟨s1 - s2, 0⟩ (momentX M)) := by
  apply m2_eq_of_parts <;> apply gi_eq_of_parts <;>
    simp only [momentS, moment0, momentX, bsumM, sideAt, gsgn, madd, mscal, gadd, gmul, ↓reduceIte,
      Bool.false_eq_true] <;> ring

/-- 1. Twice the moment along the second axis, for any shifts. -/
theorem twice_the_moment_along_the_second_axis_for_any_shifts (M : M2) (s1 s2 : ℤ) :
    mscal ⟨2, 0⟩ (momentS M s1 s2 1) = madd (mscal ⟨s1 + s2, 0⟩ (moment0 M)) (mscal ⟨s1 - s2, 0⟩ (momentY M)) := by
  apply m2_eq_of_parts <;> apply gi_eq_of_parts <;>
    simp only [momentS, moment0, momentY, bsumM, sideAt, gsgn, madd, mscal, gadd, gmul, ↓reduceIte,
      Bool.false_eq_true] <;> ring

/-- 1. Twice the moment along the third axis, for any shifts. -/
theorem twice_the_moment_along_the_third_axis_for_any_shifts (M : M2) (s1 s2 : ℤ) :
    mscal ⟨2, 0⟩ (momentS M s1 s2 2) = madd (mscal ⟨s1 + s2, 0⟩ (moment0 M)) (mscal ⟨s1 - s2, 0⟩ (momentZ M)) := by
  apply m2_eq_of_parts <;> apply gi_eq_of_parts <;>
    simp only [momentS, moment0, momentZ, bsumM, sideAt, gsgn, madd, mscal, gadd, gmul, ↓reduceIte,
      Bool.false_eq_true] <;> ring

/-- 1. Opposite shifts s, -s give s times the tree's moments. -/
theorem opposite_shifts_give_the_shift_times_the_trees_moments (M : M2) (s : ℤ) :
    momentS M s (-s) 0 = mscal ⟨s, 0⟩ (momentX M) ∧ momentS M s (-s) 1 = mscal ⟨s, 0⟩ (momentY M) ∧
      momentS M s (-s) 2 = mscal ⟨s, 0⟩ (momentZ M) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply m2_eq_of_parts <;> apply gi_eq_of_parts <;>
    simp only [momentS, momentX, momentY, momentZ, bsumM, sideAt, gsgn, madd, mscal, gadd, gmul, ↓reduceIte,
      Bool.false_eq_true] <;> ring

/-- 1. The tree's shifts, +1 and -1, give the tree's moments. -/
theorem the_trees_shifts_give_the_trees_moments (M : M2) :
    momentS M 1 (-1) 0 = momentX M ∧ momentS M 1 (-1) 1 = momentY M ∧ momentS M 1 (-1) 2 = momentZ M := by
  refine ⟨?_, ?_, ?_⟩ <;> apply m2_eq_of_parts <;> apply gi_eq_of_parts <;>
    simp only [momentS, momentX, momentY, momentZ, bsumM, sideAt, gsgn, madd, mscal, gadd, gmul, ↓reduceIte,
      Bool.false_eq_true]

theorem the_trace_of_a_sum (A B : M2) : mtrace (madd A B) = gadd (mtrace A) (mtrace B) := by
  apply gi_eq_of_parts <;> simp only [mtrace, madd, gadd] <;> ring

theorem the_trace_of_a_multiple (g : GI) (A : M2) : mtrace (mscal g A) = gmul g (mtrace A) := by
  apply gi_eq_of_parts <;> simp only [mtrace, mscal, gadd, gmul] <;> ring

/-- 2. Every frame of the relay: a cube of trace not nought, tree's moments of trace nought and not nought. -/
theorem every_frame_of_the_relay_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought :
    ∀ u v n : Fin 4,
      mtrace (moment0 (frame u v n relayM)) ≠ gzero ∧
      mtrace (momentX (frame u v n relayM)) = gzero ∧ mtrace (momentY (frame u v n relayM)) = gzero ∧
      mtrace (momentZ (frame u v n relayM)) = gzero ∧
      momentX (frame u v n relayM) ≠ ⟨gzero, gzero, gzero, gzero⟩ := by
  decide +kernel

/-- 2. Every frame of the mirror: the same. -/
theorem every_frame_of_the_mirror_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought :
    ∀ u v n : Fin 4,
      mtrace (moment0 (frame u v n mirrorM)) ≠ gzero ∧
      mtrace (momentX (frame u v n mirrorM)) = gzero ∧ mtrace (momentY (frame u v n mirrorM)) = gzero ∧
      mtrace (momentZ (frame u v n mirrorM)) = gzero ∧
      momentX (frame u v n mirrorM) ≠ ⟨gzero, gzero, gzero, gzero⟩ := by
  decide +kernel

theorem twice_the_trace (M : M2) (s1 s2 : ℤ) (hX : mtrace (momentX M) = gzero) (hY : mtrace (momentY M) = gzero)
    (hZ : mtrace (momentZ M) = gzero) (j : Fin 3) :
    gmul ⟨2, 0⟩ (mtrace (momentS M s1 s2 j)) = gmul ⟨s1 + s2, 0⟩ (mtrace (moment0 M)) := by
  rw [← the_trace_of_a_multiple]
  fin_cases j
  · show mtrace (mscal ⟨2, 0⟩ (momentS M s1 s2 0)) = _
    rw [twice_the_moment_along_the_first_axis_for_any_shifts, the_trace_of_a_sum, the_trace_of_a_multiple,
      the_trace_of_a_multiple, hX]
    apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero] <;> ring
  · show mtrace (mscal ⟨2, 0⟩ (momentS M s1 s2 1)) = _
    rw [twice_the_moment_along_the_second_axis_for_any_shifts, the_trace_of_a_sum, the_trace_of_a_multiple,
      the_trace_of_a_multiple, hY]
    apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero] <;> ring
  · show mtrace (mscal ⟨2, 0⟩ (momentS M s1 s2 2)) = _
    rw [twice_the_moment_along_the_third_axis_for_any_shifts, the_trace_of_a_sum, the_trace_of_a_multiple,
      the_trace_of_a_multiple, hZ]
    apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero] <;> ring

/-- 3. No drift exactly when the shifts cancel, for a coin whose cube has trace not nought and whose tree's moments
have trace nought. -/
theorem no_drift_exactly_when_the_shifts_cancel (M : M2) (hT : mtrace (moment0 M) ≠ gzero)
    (hX : mtrace (momentX M) = gzero) (hY : mtrace (momentY M) = gzero) (hZ : mtrace (momentZ M) = gzero)
    (s1 s2 : ℤ) : NoDrift M s1 s2 ↔ s1 + s2 = 0 := by
  constructor
  · intro h
    have e := twice_the_trace M s1 s2 hX hY hZ 0
    rw [h 0] at e
    have e2 : gmul ⟨s1 + s2, 0⟩ (mtrace (moment0 M)) = gzero := by
      rw [← e]; apply gi_eq_of_parts <;> simp only [gmul, gzero] <;> ring
    rcases a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ e2 with h0 | h0
    · exact congrArg GI.re h0
    · exact absurd h0 hT
  · intro h j
    have e := twice_the_trace M s1 s2 hX hY hZ j
    rw [h] at e
    have e2 : gmul ⟨2, 0⟩ (mtrace (momentS M s1 s2 j)) = gzero := by
      rw [e]; apply gi_eq_of_parts <;> simp only [gmul, gzero] <;> ring
    rcases a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ e2 with h0 | h0
    · exact absurd (congrArg GI.re h0) (by simp [gzero])
    · exact h0

/-- 3. With no drift, something moves exactly when the shift is not nought. -/
theorem with_no_drift_something_moves_exactly_when_the_shift_is_not_nought (M : M2)
    (hne : momentX M ≠ ⟨gzero, gzero, gzero, gzero⟩) (s : ℤ) : Moves M s (-s) ↔ s ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := opposite_shifts_give_the_shift_times_the_trees_moments M s
  constructor
  · rintro ⟨j, hj⟩ hs
    apply hj
    fin_cases j
    · show momentS M s (-s) 0 = _
      rw [h0, hs]; apply m2_eq_of_parts <;> apply gi_eq_of_parts <;> simp [mscal, gmul, gzero]
    · show momentS M s (-s) 1 = _
      rw [h1, hs]; apply m2_eq_of_parts <;> apply gi_eq_of_parts <;> simp [mscal, gmul, gzero]
    · show momentS M s (-s) 2 = _
      rw [h2, hs]; apply m2_eq_of_parts <;> apply gi_eq_of_parts <;> simp [mscal, gmul, gzero]
  · intro hs
    refine ⟨0, ?_⟩
    rw [h0]
    intro hz
    apply hne
    have hg : (⟨s, 0⟩ : GI) ≠ gzero := fun h => hs (congrArg GI.re h)
    have ea := (a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ (congrArg M2.a hz)).resolve_left hg
    have eb := (a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ (congrArg M2.b hz)).resolve_left hg
    have ec := (a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ (congrArg M2.c hz)).resolve_left hg
    have ed := (a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ (congrArg M2.d hz)).resolve_left hg
    exact m2_eq_of_parts ea eb ec ed

/-- 4. For shifts of at most one place, no drift and something moving leave the tree's shifts and their reverse. -/
theorem no_drift_and_something_moving_leave_the_trees_shifts_and_their_reverse (M : M2)
    (hT : mtrace (moment0 M) ≠ gzero) (hX : mtrace (momentX M) = gzero) (hY : mtrace (momentY M) = gzero)
    (hZ : mtrace (momentZ M) = gzero) (hne : momentX M ≠ ⟨gzero, gzero, gzero, gzero⟩) (p q : Fin 3) :
    (NoDrift M (shiftOf p) (shiftOf q) ∧ Moves M (shiftOf p) (shiftOf q)) ↔ ((p, q) = (2, 0) ∨ (p, q) = (0, 2)) := by
  rw [no_drift_exactly_when_the_shifts_cancel M hT hX hY hZ]
  constructor
  · rintro ⟨hc, hm⟩
    have hq : shiftOf q = -shiftOf p := by linarith
    rw [hq, with_no_drift_something_moves_exactly_when_the_shift_is_not_nought M hne] at hm
    revert hc hm; revert p q; decide
  · intro h
    have hc : shiftOf p + shiftOf q = 0 := by rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> rfl
    refine ⟨hc, ?_⟩
    have hq : shiftOf q = -shiftOf p := by linarith
    rw [hq, with_no_drift_something_moves_exactly_when_the_shift_is_not_nought M hne]
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide

end APFSib.TickForm
