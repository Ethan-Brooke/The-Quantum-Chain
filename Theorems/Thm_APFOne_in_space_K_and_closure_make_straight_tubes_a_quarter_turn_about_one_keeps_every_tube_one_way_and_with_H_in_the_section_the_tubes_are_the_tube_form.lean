/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_in_space_K_and_closure_make_straight_tubes_a_quarter_turn_about_one_keeps_every_tube_one_way_and_with_H_in_the_section_the_tubes_are_the_tube_form
title: In space, K and closure make straight tubes; a quarter turn about a line along the third axis that keeps the
 loop squares leaves no tube along the first or second axis; and with H in the plane section the tubes are the tube
 form, the same at every height
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:51 Pacific: "see sibs latest and proceed". NOTE 460,
 section 3, steps 1, 3 and 4, typed here. Row 495 for the plane. Record 135.
status: PROVED, of the definitions on file, for every flux on the squares of the grid. Two steps of NOTE 460,
 section 3, stay by hand and are this file's hypotheses: that H in space gives the quarter turn about the axis of a
 tube (turnKeeps), and that H in space gives H in the plane section. Both rest on which turns of the grid keep a
 loop square with its count, as NOTE 460 argues.
statement: in words.
 1. Under K, two loop squares with a common corner are one square.
 2. Under K and closure, a loop square's flux goes on unchanged into the next square along its normal, both ways:
    every loop square lies in a straight tube.
 3. Along the first axis and along the third, a tube's flux is the same at every step.
 4. Under K and closure, if the quarter turn about some line along the third axis keeps the loop squares, then no
    loop square has its normal along the first or second axis.
 5. Then the plane section at every height meets K, and it is the same at every height.
 6. So, with H in the section, the loop squares are the tube form: tubes along the third axis whose cross-section is
    the tube array, the same at every height.
note: Beside the chain. Plain arithmetic of the grid. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TubesInSpaceFluxThroughTheSquaresOfTheGridACornerKInSpaceClosureTheQuarterTurnAboutALineAlongTheThirdAxisAndThePlaneSection
import Theorems.Thm_APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form

set_option autoImplicit false

namespace APFOne.TubesInSpace

theorem three (n : Fin 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  revert n; decide

variable (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)

/-- 1. Under K, two loop squares with a common corner are one square. -/
theorem one_square3 (hK : K3 f) {v : ℤ × ℤ × ℤ} {n n' : Fin 3} {c c' : ℤ × ℤ × ℤ} (h : f n c ≠ 0)
    (h' : f n' c' ≠ 0) (hc : corner3 v n c) (hc' : corner3 v n' c') : n = n' ∧ c = c' := by
  obtain ⟨u, -, hu⟩ := hK v
  have e := (hu (n, c) ⟨h, hc⟩).trans (hu (n', c') ⟨h', hc'⟩).symm
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem zero_of_share (hK : K3 f) {v : ℤ × ℤ × ℤ} {n n' : Fin 3} {c c' : ℤ × ℤ × ℤ} (h : f n c ≠ 0)
    (hc : corner3 v n c) (hc' : corner3 v n' c') (hne : n ≠ n') : f n' c' = 0 := by
  by_contra h'
  exact hne (one_square3 f hK h h' hc hc').1

/-- 2a. A loop square's flux goes on into the next square along its normal. -/
theorem straight (hK : K3 f) (hC : closure f) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : f n c ≠ 0) :
    f n (up n c) = f n c := by
  obtain ⟨x, y, z⟩ := c
  have hcl := hC (x, y, z)
  simp only [up] at hcl ⊢
  rcases three n with rfl | rfl | rfl
  · have a1 := zero_of_share f hK (v := (x, y, z)) (n' := 1) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x, y + 1, z)) (n' := 1) (c' := (x, y + 1, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x, y, z)) (n' := 2) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x, y, z + 1)) (n' := 2) (c' := (x, y, z + 1)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    simpa [sub_eq_zero] using hcl
  · have a1 := zero_of_share f hK (v := (x, y, z)) (n' := 0) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x + 1, y, z)) (n' := 0) (c' := (x + 1, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x, y, z)) (n' := 2) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x, y, z + 1)) (n' := 2) (c' := (x, y, z + 1)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    simpa [sub_eq_zero] using hcl
  · have a1 := zero_of_share f hK (v := (x, y, z)) (n' := 0) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x + 1, y, z)) (n' := 0) (c' := (x + 1, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x, y, z)) (n' := 1) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x, y + 1, z)) (n' := 1) (c' := (x, y + 1, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    simpa [sub_eq_zero] using hcl

/-- 2b. And back into the square before it. -/
theorem straight_down (hK : K3 f) (hC : closure f) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : f n (up n c) ≠ 0) :
    f n c = f n (up n c) := by
  obtain ⟨x, y, z⟩ := c
  have hcl := hC (x, y, z)
  simp only [up] at hcl h ⊢
  rcases three n with rfl | rfl | rfl
  · have a1 := zero_of_share f hK (v := (x + 1, y, z)) (n' := 1) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x + 1, y + 1, z)) (n' := 1) (c' := (x, y + 1, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x + 1, y, z)) (n' := 2) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x + 1, y, z + 1)) (n' := 2) (c' := (x, y, z + 1)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    have := hcl; simp only [sub_self, add_zero] at this
    exact (sub_eq_zero.mp this).symm
  · have a1 := zero_of_share f hK (v := (x, y + 1, z)) (n' := 0) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x + 1, y + 1, z)) (n' := 0) (c' := (x + 1, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x, y + 1, z)) (n' := 2) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x, y + 1, z + 1)) (n' := 2) (c' := (x, y, z + 1)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    have := hcl; simp only [sub_self, zero_add, add_zero] at this
    exact (sub_eq_zero.mp this).symm
  · have a1 := zero_of_share f hK (v := (x, y, z + 1)) (n' := 0) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a2 := zero_of_share f hK (v := (x + 1, y, z + 1)) (n' := 0) (c' := (x + 1, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a3 := zero_of_share f hK (v := (x, y, z + 1)) (n' := 1) (c' := (x, y, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    have a4 := zero_of_share f hK (v := (x, y + 1, z + 1)) (n' := 1) (c' := (x, y + 1, z)) h
      (by dsimp only [corner3]; omega) (by dsimp only [corner3]; omega) (by decide)
    rw [a1, a2, a3, a4] at hcl
    have := hcl; simp only [sub_self, zero_add] at this
    exact (sub_eq_zero.mp this).symm

/-- 3a. Along the first axis a tube's flux is the same at every step. -/
theorem along0 (hK : K3 f) (hC : closure f) (x y z : ℤ) (h : f 0 (x, y, z) ≠ 0) (x' : ℤ) :
    f 0 (x', y, z) = f 0 (x, y, z) := by
  have fwd : ∀ k : ℕ, f 0 (x + k, y, z) = f 0 (x, y, z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : f 0 (x + k, y, z) ≠ 0 := by rw [ih]; exact h
      have s := straight f hK hC 0 (x + k, y, z) hk
      simp only [up] at s
      rw [show x + ((k + 1 : ℕ) : ℤ) = x + (k : ℤ) + 1 by push_cast; omega, s, ih]
  have bwd : ∀ k : ℕ, f 0 (x - k, y, z) = f 0 (x, y, z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x - ((k + 1 : ℕ) : ℤ) + 1 = x - (k : ℤ) := by push_cast; omega
      have hk : f 0 (up 0 (x - ((k + 1 : ℕ) : ℤ), y, z)) ≠ 0 := by
        simp only [up]; rw [e, ih]; exact h
      have s := straight_down f hK hC 0 _ hk
      simp only [up] at s
      rw [s, e, ih]
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (x' - x)
  · rw [show x' = x + k by omega]; exact fwd k
  · rw [show x' = x - k by omega]; exact bwd k

/-- 3b. Along the third axis likewise. -/
theorem along2 (hK : K3 f) (hC : closure f) (x y z : ℤ) (h : f 2 (x, y, z) ≠ 0) (z' : ℤ) :
    f 2 (x, y, z') = f 2 (x, y, z) := by
  have fwd : ∀ k : ℕ, f 2 (x, y, z + k) = f 2 (x, y, z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : f 2 (x, y, z + k) ≠ 0 := by rw [ih]; exact h
      have s := straight f hK hC 2 (x, y, z + k) hk
      simp only [up] at s
      rw [show z + ((k + 1 : ℕ) : ℤ) = z + (k : ℤ) + 1 by push_cast; omega, s, ih]
  have bwd : ∀ k : ℕ, f 2 (x, y, z - k) = f 2 (x, y, z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z - ((k + 1 : ℕ) : ℤ) + 1 = z - (k : ℤ) := by push_cast; omega
      have hk : f 2 (up 2 (x, y, z - ((k + 1 : ℕ) : ℤ))) ≠ 0 := by
        simp only [up]; rw [e, ih]; exact h
      have s := straight_down f hK hC 2 _ hk
      simp only [up] at s
      rw [s, e, ih]
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (z' - z)
  · rw [show z' = z + k by omega]; exact fwd k
  · rw [show z' = z - k by omega]; exact bwd k

/-- 4. **One tube direction.** Under K and closure, a quarter turn about a line along the third axis that keeps the
loop squares leaves no loop square with its normal along the first or second axis. -/
theorem no_tube_across (hK : K3 f) (hC : closure f) (a b : ℤ) (hT : turnKeeps a b f) :
    ∀ c, f 0 c = 0 ∧ f 1 c = 0 := by
  have hx : ∀ c, f 0 c = 0 := by
    rintro ⟨x, y, z⟩
    by_contra h
    have h1 : f 0 (a + b - y, y, z) ≠ 0 := by rw [along0 f hK hC x y z h]; exact h
    have h2' : f 0 (y - b + a, y, z) ≠ 0 := by rw [along0 f hK hC x y z h]; exact h
    have h2 := hT 0 (y - b + a, y, z) h2'
    simp only [turnN, turnC] at h2
    rw [show b - a + (y - b + a) = y by omega] at h2
    have := one_square3 f hK (v := (a + b - y, y, z)) h1 h2 (by dsimp only [corner3]; omega)
      (by dsimp only [corner3]; omega)
    exact absurd this.1 (by decide)
  refine fun c => ⟨hx c, ?_⟩
  obtain ⟨x, y, z⟩ := c
  by_contra h
  have := hT 1 (x, y, z) h
  simp only [turnN, turnC] at this
  exact this (hx _)

/-- 5a. Then the plane section at every height meets K. -/
theorem the_section_meets_K (hK : K3 f) (hx : ∀ c, f 0 c = 0 ∧ f 1 c = 0) (z : ℤ) :
    APFOne.TilingUnderH.K (section3 f z) := by
  rintro ⟨p1, p2⟩
  obtain ⟨⟨n, c⟩, ⟨hnz, hc⟩, hu⟩ := hK (p1, p2, z)
  have hn : n = 2 := by
    rcases three n with rfl | rfl | rfl
    · exact absurd (hx c).1 hnz
    · exact absurd (hx c).2 hnz
    · rfl
  subst hn
  obtain ⟨c1, c2, c3⟩ := c
  simp only [corner3] at hc
  refine ⟨(c1, c2), ⟨?_, ?_⟩, ?_⟩
  · show f 2 (c1, c2, z) ≠ 0
    rw [show z = c3 by omega]; exact hnz
  · simp only [APFOne.TilingUnderH.corner]; omega
  · rintro ⟨s1, s2⟩ ⟨hs, hcs⟩
    simp only [APFOne.TilingUnderH.corner] at hcs
    have := hu (2, (s1, s2, z)) ⟨hs, by dsimp only [corner3]; omega⟩
    simp only [Prod.mk.injEq] at this ⊢
    omega

/-- 5b. And it is the same at every height. -/
theorem the_section_is_the_same_at_every_height (hK : K3 f) (hC : closure f) (z : ℤ) :
    section3 f z = section3 f 0 := by
  ext ⟨s1, s2⟩
  show f 2 (s1, s2, z) ≠ 0 ↔ f 2 (s1, s2, 0) ≠ 0
  constructor
  · intro h; rw [along2 f hK hC s1 s2 z h 0]; exact h
  · intro h; rw [along2 f hK hC s1 s2 0 h z]; exact h

/-- 6. **The tubes are the tube form.** Under K and closure, with a quarter turn about a line along the third axis
that keeps the loop squares, and with H in the section, every loop square has its normal along the third axis, and
the section at every height is one and the same tube array. -/
theorem in_space_the_tubes_are_the_tube_form (hK : K3 f) (hC : closure f) (a b : ℤ) (hT : turnKeeps a b f)
    (hH : APFOne.TilingUnderH.H (section3 f 0)) :
    (∀ c, f 0 c = 0 ∧ f 1 c = 0) ∧ ∃ s0, ∀ z, section3 f z = APFOne.TilingUnderH.tubeArray s0 := by
  have hx := no_tube_across f hK hC a b hT
  obtain ⟨s0, hs0⟩ := APFOne.TilingUnderH.K_and_H_give_the_tube_array _ (the_section_meets_K f hK hx 0) hH
  exact ⟨hx, s0, fun z => by rw [the_section_is_the_same_at_every_height f hK hC z, hs0]⟩

end APFOne.TubesInSpace
