/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_with_one_turned_square_at_every_place_every_squares_corners_grouped_by_loop_are_kept_by_its_own_half_turn_just_where_the_world_is_a_tube_array
title: With one turned square at every place, every square's corners grouped by loop are kept by its own half turn
 just where the world is a tube array
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 10:30 Pacific: "b": look for a reason the counts have
 a symmetry the run lacks. Pass 615 (the run carries no quarter turn); passes 609 and 610 (beside, mem_of_eq,
 tube_of_lattice, the sheared tiling). By script beforehand (scr616/local3.py): on the tori of side 4, 6 and 8,
 exactly the tube arrays among all patterns with one turned square at every place have no square meeting three
 loops.
status: SUPPLIED hypotheses, named in each statement: K, and the local condition of the definitions file. No turn of
 the whole world is supplied.
statement:
 1. Above a turned square lies the next in line, or the two half a step off.
 2. Under K and the local condition, the next square along each axis, both ways, is turned: a square half a step
    off would leave a square between with three loops at its corners, which its own half turn does not keep.
 3. So every square an even number of steps along each axis is turned.
 4. **Under K, every square's corners grouped by loop are kept by its own half turn just where the world is a tube
    array.** One way is statements 2 and 3 with pass 610; the other is the tube array's own arithmetic.
 5. The control: the sheared tiling meets K, and the square between two of its shifted rows is not kept.
note: The condition is local: each square is asked about its own four corners, under its own half turn, twice
 round. Neither a quarter turn nor any turn of the whole world is asked.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TwoPlacesOnOneTurnedSquareTheHalfTurnAboutASquaresCentreAndEverySquaresCornersGroupedByLoopKeptByItsOwnHalfTurn
import Theorems.Thm_APFOccupant_any_quarter_turn_of_the_grid_keeping_a_world_with_one_turned_square_at_every_place_makes_it_the_tube_array_and_no_quarter_turn_about_a_place_keeps_one
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.LocalHalfTurn

open APFOne.TilingUnderH APFOccupant.OneRound

/-- 1. Above a turned square: the next in line, or the two half a step off. -/
theorem above (S : Set (ℤ × ℤ)) (hK : K S) (a b : ℤ) (hs : (a, b) ∈ S) :
    (a, b + 2) ∈ S ∨ ((a - 1, b + 2) ∈ S ∧ (a + 1, b + 2) ∈ S) := by
  obtain ⟨⟨x, y⟩, ⟨h1, c1⟩, -⟩ := hK (a, b + 2)
  obtain ⟨⟨x', y'⟩, ⟨h2, c2⟩, -⟩ := hK (a + 1, b + 2)
  simp only [corner] at c1 c2
  have hy : y = b + 2 := by
    by_contra hne
    have e := one_square S hK (v := (a, b + 1)) h1 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  have hy' : y' = b + 2 := by
    by_contra hne
    have e := one_square S hK (v := (a + 1, b + 1)) h2 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hy; subst hy'
  rcases (show x = a - 1 ∨ x = a by omega) with rfl | rfl
  · rcases (show x' = a ∨ x' = a + 1 by omega) with rfl | rfl
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl h1

/-- 2a. Under K and the local condition, the next square along the first axis is turned. -/
theorem the_next_along (S : Set (ℤ × ℤ)) (hK : K S) (hL : KeptByEachSquaresHalfTurn S) (a b : ℤ)
    (hs : (a, b) ∈ S) : (a + 2, b) ∈ S := by
  rcases beside S hK a b hs with h | ⟨h1, -⟩
  · exact h
  · exfalso
    have hsame : SameLoop S (a + 1, b) (a + 1, b + 1) :=
      ⟨(a, b), hs, by simp only [corner]; omega, by simp only [corner]; omega⟩
    obtain ⟨⟨t1, t2⟩, ht, c1, c2⟩ := (hL (a + 1, b) (a + 1, b) (a + 1, b + 1) (by simp only [corner]; omega)
      (by simp only [corner]; omega)).1 hsame
    simp only [halfAbout, corner] at c1 c2
    rcases (show t1 = a + 1 ∨ t1 = a + 2 by omega) with rfl | rfl
    · have e := one_square S hK (v := (a + 1, b)) ht hs (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := one_square S hK (v := (a + 2, b)) ht h1 (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega

/-- 2b. Under K and the local condition, the next square along the second axis is turned. -/
theorem the_next_above (S : Set (ℤ × ℤ)) (hK : K S) (hL : KeptByEachSquaresHalfTurn S) (a b : ℤ)
    (hs : (a, b) ∈ S) : (a, b + 2) ∈ S := by
  rcases above S hK a b hs with h | ⟨h1, -⟩
  · exact h
  · exfalso
    have hsame : SameLoop S (a, b + 1) (a + 1, b + 1) :=
      ⟨(a, b), hs, by simp only [corner]; omega, by simp only [corner]; omega⟩
    obtain ⟨⟨t1, t2⟩, ht, c1, c2⟩ := (hL (a, b + 1) (a, b + 1) (a + 1, b + 1) (by simp only [corner]; omega)
      (by simp only [corner]; omega)).1 hsame
    simp only [halfAbout, corner] at c1 c2
    rcases (show t2 = b + 1 ∨ t2 = b + 2 by omega) with rfl | rfl
    · have e := one_square S hK (v := (a, b + 1)) ht hs (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := one_square S hK (v := (a, b + 2)) ht h1 (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega

/-- 2c. Under K and the local condition, the square before along the first axis is turned. -/
theorem the_next_back (S : Set (ℤ × ℤ)) (hK : K S) (hL : KeptByEachSquaresHalfTurn S) (a b : ℤ)
    (hs : (a, b) ∈ S) : (a - 2, b) ∈ S := by
  obtain ⟨⟨x, y⟩, ⟨ht, c⟩, -⟩ := hK (a - 1, b)
  simp only [corner] at c
  have hx : x = a - 2 := by
    by_contra hne
    have e := one_square S hK (v := (a, b)) ht hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hx
  have hr := the_next_along S hK hL (a - 2) y ht
  have hy : y = b := by
    by_contra hne
    have e := one_square S hK (v := (a, b)) hr hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hy
  exact ht

/-- 2d. Under K and the local condition, the square below along the second axis is turned. -/
theorem the_next_below (S : Set (ℤ × ℤ)) (hK : K S) (hL : KeptByEachSquaresHalfTurn S) (a b : ℤ)
    (hs : (a, b) ∈ S) : (a, b - 2) ∈ S := by
  obtain ⟨⟨x, y⟩, ⟨ht, c⟩, -⟩ := hK (a, b - 1)
  simp only [corner] at c
  have hy : y = b - 2 := by
    by_contra hne
    have e := one_square S hK (v := (a, b)) ht hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hy
  have hu := the_next_above S hK hL x (b - 2) ht
  have hx : x = a := by
    by_contra hne
    have e := one_square S hK (v := (a, b)) hu hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  subst hx
  exact ht

/-- 3. So every square an even number of steps along each axis is turned. -/
theorem every_even_move (S : Set (ℤ × ℤ)) (hK : K S) (hL : KeptByEachSquaresHalfTurn S) (a b : ℤ)
    (hs : (a, b) ∈ S) : ∀ i j : ℤ, (a + 2 * i, b + 2 * j) ∈ S := by
  have row : ∀ c d : ℤ, (c, d) ∈ S → ∀ i : ℤ, (c + 2 * i, d) ∈ S := by
    intro c d hcd i
    refine Int.induction_on i ?_ ?_ ?_
    · simpa using hcd
    · intro k ih
      exact mem_of_eq (the_next_along S hK hL _ _ ih) (by ring) rfl
    · intro k ih
      exact mem_of_eq (the_next_back S hK hL _ _ ih) (by ring) rfl
  have col : ∀ c d : ℤ, (c, d) ∈ S → ∀ j : ℤ, (c, d + 2 * j) ∈ S := by
    intro c d hcd j
    refine Int.induction_on j ?_ ?_ ?_
    · simpa using hcd
    · intro k ih
      exact mem_of_eq (the_next_above S hK hL _ _ ih) rfl (by ring)
    · intro k ih
      exact mem_of_eq (the_next_below S hK hL _ _ ih) rfl (by ring)
  intro i j
  exact col _ _ (row a b hs i) j

/-- 4a. **Under K and the local condition, the world is a tube array.** -/
theorem with_one_at_every_place_the_local_half_turns_make_a_tube_array (S : Set (ℤ × ℤ)) (hK : K S)
    (hL : KeptByEachSquaresHalfTurn S) : ∃ c, S = tubeArray c := by
  obtain ⟨⟨a, b⟩, ⟨hs, -⟩, -⟩ := hK (0, 0)
  exact ⟨(a, b), tube_of_lattice S hK a b (every_even_move S hK hL a b hs)⟩

/-- Two places lie on one square of the tube array just when they lie in one of its two-by-two cells. -/
theorem same_loop_in_the_tube_array (a b : ℤ) (v w : ℤ × ℤ) :
    SameLoop (tubeArray (a, b)) v w ↔ ((v.1 - a) / 2 = (w.1 - a) / 2 ∧ (v.2 - b) / 2 = (w.2 - b) / 2) := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  constructor
  · rintro ⟨⟨s1, s2⟩, hs, c1, c2⟩
    simp only [tubeArray, Set.mem_ofPred_eq, corner] at hs c1 c2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨(a + 2 * ((v1 - a) / 2), b + 2 * ((v2 - b) / 2)), ?_, ?_, ?_⟩
    · simp only [tubeArray, Set.mem_ofPred_eq]; omega
    · simp only [corner]; omega
    · simp only [corner]; omega

/-- 4b. The tube array meets the local condition. -/
theorem the_tube_array_meets_the_local_condition (c : ℤ × ℤ) : KeptByEachSquaresHalfTurn (tubeArray c) := by
  obtain ⟨a, b⟩ := c
  intro q v w hv hw
  rw [same_loop_in_the_tube_array, same_loop_in_the_tube_array]
  obtain ⟨q1, q2⟩ := q
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp only [halfAbout, corner] at hv hw ⊢
  constructor <;> intro h <;> omega

/-- 4. **Under K, every square's corners grouped by loop are kept by its own half turn just where the world is a
tube array.** -/
theorem the_local_half_turns_hold_just_where_the_world_is_a_tube_array (S : Set (ℤ × ℤ)) (hK : K S) :
    KeptByEachSquaresHalfTurn S ↔ ∃ c, S = tubeArray c := by
  constructor
  · exact with_one_at_every_place_the_local_half_turns_make_a_tube_array S hK
  · rintro ⟨c, rfl⟩
    exact the_tube_array_meets_the_local_condition c

/-- 5. **The control:** the sheared tiling meets K and does not meet the local condition. -/
theorem the_sheared_tiling_does_not_meet_the_local_condition :
    K shearedTiling ∧ ¬ KeptByEachSquaresHalfTurn shearedTiling := by
  refine ⟨the_sheared_tiling_meets_K, fun h => ?_⟩
  have hsame : SameLoop shearedTiling (0, 1) (1, 1) :=
    ⟨(0, 0), by simp only [shearedTiling, Set.mem_ofPred_eq]; omega, by simp only [corner]; omega,
      by simp only [corner]; omega⟩
  obtain ⟨⟨t1, t2⟩, ht, c1, c2⟩ := (h (0, 1) (0, 1) (1, 1) (by simp only [corner]; omega)
    (by simp only [corner]; omega)).1 hsame
  simp only [halfAbout, shearedTiling, Set.mem_ofPred_eq, corner] at ht c1 c2
  omega

end APFOccupant.LocalHalfTurn
