/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form
title: In the plane, K and H hold exactly for the tube array, one loop square in every two-by-two cell. So A2's
 cheapest with the unit at every place (K) and every place alike (H) gives the tube form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:28 Pacific: "proceed". Record 135 (12:14): (a) the
 interface-local target, (b) H, (c) A2's price. NOTE 457, section 2, which argued this step by hand through the fact
 that tilings by two-by-two blocks come in rows or in columns. This file does not use that fact: H gives a quarter
 turn about the centre of every loop square, and that turn with K forces each loop square's neighbours two steps
 away. Sib's 246 and 247 reach the same array from the reach and the counting of corners.
status: PROVED, of the definitions on file, for every set of squares of the plane. What K and H are said of is
 record 135: K is A2's cheapest under (c) with the unit at every place (Sib's 246, section 3); H is (b).
statement: in words.
 1. A turn and move take a corner to a corner.
 2. Under K, two loop squares with a common corner are one square.
 3. Under K and H, the quarter turn about the centre of any loop square takes loop squares to loop squares.
 4. Under K and that turn, every loop square has loop squares two steps away along both axes, both ways.
 5. So, under K and H, the loop squares are exactly the tube array through any one of them.
 6. The tube array meets K and H.
note: Beside the chain. Plain arithmetic of the plane: it says nothing of the world until record 135's readings
 are applied, and nothing of space (whether every tube runs one way is open). No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTilingUnderHASquareOfTheGridByItsLowerLeftCornerACornerTheGridsTurnsAndMovesOnPlacesAndSquaresKAndHAndTheTubeArray

set_option autoImplicit false

namespace APFOne.TilingUnderH

theorem four (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k; decide

/-- 1. A turn and move take a corner to a corner. -/
theorem corner_on (k : Fin 4) (t v s : ℤ × ℤ) (h : corner v s) :
    corner (onPlace k t v) (onSquare k t s) := by
  rcases four k with rfl | rfl | rfl | rfl <;>
    simp only [corner, onPlace, onSquare, rotBy, offs] at h ⊢ <;> omega

/-- 2. Under K, two loop squares with a common corner are one square. -/
theorem one_square (S : Set (ℤ × ℤ)) (hK : K S) {v s s' : ℤ × ℤ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hc : corner v s) (hc' : corner v s') : s = s' := by
  obtain ⟨u, -, hu⟩ := hK v
  rw [hu s ⟨hs, hc⟩, hu s' ⟨hs', hc'⟩]

/-- 3. Under K and H, the quarter turn about the centre of any loop square takes loop squares to loop squares. -/
theorem H_gives_the_quarter_turn (S : Set (ℤ × ℤ)) (hK : K S) (hH : H S) (s : ℤ × ℤ) (hs : s ∈ S)
    (s' : ℤ × ℤ) (hs' : s' ∈ S) : rotSq s s' ∈ S := by
  obtain ⟨k, t, hkeep, hpq⟩ := hH s (s.1 + 1, s.2)
  have h1 : onSquare k t s ∈ S := (hkeep s).1 hs
  have hc : corner (onPlace k t s) (onSquare k t s) := corner_on k t s s (by simp only [corner]; omega)
  rw [hpq] at hc
  have h2 : onSquare k t s = s := one_square S hK h1 hs hc (by simp only [corner]; omega)
  have h3 : onSquare k t s' ∈ S := (hkeep s').1 hs'
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := s'
  obtain ⟨t1, t2⟩ := t
  rcases four k with rfl | rfl | rfl | rfl
  · exfalso
    simp only [onSquare, onPlace, rotBy, offs, Prod.mk.injEq] at h2 hpq
    omega
  · convert h3 using 1
    simp only [onSquare, onPlace, rotBy, offs, Prod.mk.injEq, rotSq] at h2 hpq ⊢
    constructor <;> omega
  · exfalso
    simp only [onSquare, onPlace, rotBy, offs, Prod.mk.injEq] at h2 hpq
    omega
  · exfalso
    simp only [onSquare, onPlace, rotBy, offs, Prod.mk.injEq] at h2 hpq
    omega

/-- 4a. Under K and the quarter turn, every loop square has a loop square two steps along the first axis. -/
theorem two_steps_along (S : Set (ℤ × ℤ)) (hK : K S)
    (hR : ∀ s ∈ S, ∀ s' ∈ S, rotSq s s' ∈ S) (a b : ℤ) (hs : (a, b) ∈ S) : (a + 2, b) ∈ S := by
  obtain ⟨⟨x, y⟩, ⟨hs1, hc1⟩, -⟩ := hK (a + 2, b)
  have hc1' := hc1
  simp only [corner] at hc1'
  rcases hc1' with ⟨hx | hx, hy | hy⟩
  · obtain rfl : x = a + 2 := by omega
    obtain rfl : y = b := by omega
    exact hs1
  · -- the loop square below: forced off by the quarter turn
    obtain rfl : x = a + 2 := by omega
    obtain rfl : y = b - 1 := by omega
    exfalso
    have hA : (a + 1, b + 2) ∈ S := by
      have := hR (a, b) hs (a + 2, b - 1) hs1
      convert this using 1
      simp only [rotSq, Prod.mk.injEq]; constructor <;> omega
    obtain ⟨⟨x2, y2⟩, ⟨hs2, hc2⟩, -⟩ := hK (a, b + 2)
    have hc2' := hc2
    simp only [corner] at hc2'
    rcases hc2' with ⟨hx2 | hx2, hy2 | hy2⟩
    · have e := one_square S hK (v := (a + 1, b + 2)) hs2 hA (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := one_square S hK (v := (a, b + 1)) hs2 hs (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have hB : (a - 2, b + 1) ∈ S := by
        have := hR (a, b) hs (a + 1, b + 2) hA
        convert this using 1
        simp only [rotSq, Prod.mk.injEq]; constructor <;> omega
      have e := one_square S hK (v := (a - 1, b + 2)) hs2 hB (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
    · have e := one_square S hK (v := (a, b + 1)) hs2 hs (by simp only [corner]; omega)
        (by simp only [corner]; omega)
      simp only [Prod.mk.injEq] at e; omega
  · have e := one_square S hK (v := (a + 1, b)) hs1 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega
  · have e := one_square S hK (v := (a + 1, b)) hs1 hs (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e; omega

/-- 4b. And two steps every way. -/
theorem two_steps_every_way (S : Set (ℤ × ℤ)) (hK : K S)
    (hR : ∀ s ∈ S, ∀ s' ∈ S, rotSq s s' ∈ S) (a b : ℤ) (hs : (a, b) ∈ S) :
    (a + 2, b) ∈ S ∧ (a, b + 2) ∈ S ∧ (a - 2, b) ∈ S ∧ (a, b - 2) ∈ S := by
  have h1 := two_steps_along S hK hR a b hs
  have h2 : (a, b + 2) ∈ S := by
    have := hR (a, b) hs (a + 2, b) h1
    convert this using 1
    simp only [rotSq, Prod.mk.injEq]; constructor <;> omega
  have h3 : (a - 2, b) ∈ S := by
    have := hR (a, b) hs (a, b + 2) h2
    convert this using 1
    simp only [rotSq, Prod.mk.injEq]; constructor <;> omega
  have h4 : (a, b - 2) ∈ S := by
    have := hR (a, b) hs (a - 2, b) h3
    convert this using 1
    simp only [rotSq, Prod.mk.injEq]; constructor <;> omega
  exact ⟨h1, h2, h3, h4⟩

theorem every_even_move (S : Set (ℤ × ℤ)) (hK : K S)
    (hR : ∀ s ∈ S, ∀ s' ∈ S, rotSq s s' ∈ S) (a b : ℤ) (hs : (a, b) ∈ S) (m n : ℤ) :
    (a + 2 * m, b + 2 * n) ∈ S := by
  have up : ∀ (c d : ℤ), (c, d) ∈ S → ∀ i : ℕ, (c + 2 * (i : ℤ), d) ∈ S ∧ (c - 2 * (i : ℤ), d) ∈ S ∧
      (c, d + 2 * (i : ℤ)) ∈ S ∧ (c, d - 2 * (i : ℤ)) ∈ S := by
    intro c d hcd i
    induction i with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; exact ⟨hcd, hcd, hcd, hcd⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have g1 := (two_steps_every_way S hK hR _ _ h1).1
      have g2 := (two_steps_every_way S hK hR _ _ h2).2.2.1
      have g3 := (two_steps_every_way S hK hR _ _ h3).2.1
      have g4 := (two_steps_every_way S hK hR _ _ h4).2.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert g1 using 2; push_cast; omega
      · convert g2 using 2; push_cast; omega
      · convert g3 using 2; push_cast; omega
      · convert g4 using 2; push_cast; omega
  have hx : (a + 2 * m, b) ∈ S := by
    obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact (up a b hs i).1
    · have := (up a b hs i).2.1
      convert this using 2; omega
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact (up _ _ hx j).2.2.1
  · have := (up _ _ hx j).2.2.2
    convert this using 2; omega

/-- 5. **Under K and H the loop squares are exactly the tube array through any one of them.** -/
theorem K_and_H_give_the_tube_array (S : Set (ℤ × ℤ)) (hK : K S) (hH : H S) :
    ∃ s0 : ℤ × ℤ, S = tubeArray s0 := by
  have hR := H_gives_the_quarter_turn S hK hH
  obtain ⟨⟨a, b⟩, ⟨hs0, -⟩, -⟩ := hK (0, 0)
  refine ⟨(a, b), Set.ext fun s => ?_⟩
  obtain ⟨p, q⟩ := s
  simp only [tubeArray, Set.mem_ofPred_eq]
  constructor
  · intro hs
    have hc : (a + 2 * ((p - a) / 2), b + 2 * ((q - b) / 2)) ∈ S :=
      every_even_move S hK hR a b hs0 _ _
    have e := one_square S hK (v := (p, q)) hs hc (by simp only [corner]; omega)
      (by simp only [corner]; omega)
    simp only [Prod.mk.injEq] at e
    omega
  · rintro ⟨h1, h2⟩
    have := every_even_move S hK hR a b hs0 ((p - a) / 2) ((q - b) / 2)
    convert this using 2 <;> omega

/-- 6. **The tube array meets K and H.** -/
theorem the_tube_array_meets_K (s0 : ℤ × ℤ) : K (tubeArray s0) := by
  intro v
  refine ⟨(v.1 - (v.1 - s0.1) % 2, v.2 - (v.2 - s0.2) % 2), ⟨?_, ?_⟩, ?_⟩
  · simp only [tubeArray, Set.mem_ofPred_eq]; omega
  · simp only [corner]; omega
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    simp only [tubeArray, Set.mem_ofPred_eq] at h1
    simp only [corner] at h2
    simp only [Prod.mk.injEq]
    omega

theorem the_tube_array_meets_H (s0 : ℤ × ℤ) : H (tubeArray s0) := by
  intro p q
  obtain ⟨a, b⟩ := s0
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have e1 : (p1 - a) % 2 = 0 ∨ (p1 - a) % 2 = 1 := by omega
  have e2 : (p2 - b) % 2 = 0 ∨ (p2 - b) % 2 = 1 := by omega
  have e3 : (q1 - a) % 2 = 0 ∨ (q1 - a) % 2 = 1 := by omega
  have e4 : (q2 - b) % 2 = 0 ∨ (q2 - b) % 2 = 1 := by omega
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> rcases e4 with e4 | e4 <;>
  first
  | (refine ⟨0, (q1 - (rotBy 0 (p1, p2)).1, q2 - (rotBy 0 (p1, p2)).2), fun s => ?_, ?_⟩
     obtain ⟨x, y⟩ := s
     simp only [tubeArray, Set.mem_ofPred_eq, onSquare, rotBy, offs]
     constructor <;> intro h <;> omega
     simp only [onPlace, rotBy, Prod.mk.injEq]
     constructor <;> omega)
  | (refine ⟨1, (q1 - (rotBy 1 (p1, p2)).1, q2 - (rotBy 1 (p1, p2)).2), fun s => ?_, ?_⟩
     obtain ⟨x, y⟩ := s
     simp only [tubeArray, Set.mem_ofPred_eq, onSquare, rotBy, offs]
     constructor <;> intro h <;> omega
     simp only [onPlace, rotBy, Prod.mk.injEq]
     constructor <;> omega)
  | (refine ⟨2, (q1 - (rotBy 2 (p1, p2)).1, q2 - (rotBy 2 (p1, p2)).2), fun s => ?_, ?_⟩
     obtain ⟨x, y⟩ := s
     simp only [tubeArray, Set.mem_ofPred_eq, onSquare, rotBy, offs]
     constructor <;> intro h <;> omega
     simp only [onPlace, rotBy, Prod.mk.injEq]
     constructor <;> omega)
  | (refine ⟨3, (q1 - (rotBy 3 (p1, p2)).1, q2 - (rotBy 3 (p1, p2)).2), fun s => ?_, ?_⟩
     obtain ⟨x, y⟩ := s
     simp only [tubeArray, Set.mem_ofPred_eq, onSquare, rotBy, offs]
     constructor <;> intro h <;> omega
     simp only [onPlace, rotBy, Prod.mk.injEq]
     constructor <;> omega)

end APFOne.TilingUnderH
