/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_coverage_read_statements_for_strip_homogeneity
title: Coverage read in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, CoverageRead159.lean and its original source and build records.
statement: On planar unit-or-zero flux, the two horizontal rectangles incident on a vertex detect exactly local existence. No uniqueness of the incident square is assumed.
-/
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.CoverageRead159

open APFOne.TubesInSpace Seeker.Incidence139 Seeker.Patterns139 Seeker.Rect616

private theorem binarySum {a b : ZMod 4} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem oneEdge (A : ℤ → ℤ → ZMod 4) (h : ∀ x y, A x y = 0 ∨ A x y = 1)
    (x y z : ℤ) :
    horizontal (links A) x y z ≠ 0 ↔ A x y ≠ 0 ∨ A x (y-1) ≠ 0 := by
  rw [horizontalSum]
  simp only [xy, prescribed, if_true]
  exact binarySum (h _ _) (h _ _)

/-- On planar unit-or-zero flux, the two horizontal rectangles incident on a
vertex detect exactly local existence. No uniqueness of the incident square is assumed. -/
theorem coverageIff (A : ℤ → ℤ → ZMod 4) (h : ∀ x y, A x y = 0 ∨ A x y = 1)
    (x y z : ℤ) :
    (∃ n s, squareFlux (links A) n s ≠ 0 ∧ corner3 (x,y,z) n s) ↔
      horizontal (links A) x y z ≠ 0 ∨ horizontal (links A) (x-1) y z ≠ 0 := by
  rw [oneEdge A h,oneEdge A h]
  constructor
  · rintro ⟨n,⟨i,j,k⟩,hot,atVertex⟩
    have planar : n = 2 := by
      by_contra off
      exact hot (by simp [prescribed,off])
    subst n
    have on : A i j ≠ 0 := by simpa only [prescribed,if_true] using hot
    change z = k ∧ (x-i = 0 ∨ x-i = 1) ∧ (y-j = 0 ∨ y-j = 1) at atVertex
    have hi : i = x ∨ i = x-1 := by omega
    have hj : j = y ∨ j = y-1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> tauto
  · have build (i j : ℤ) (hot : A i j ≠ 0) (hi : i = x ∨ i = x-1)
        (hj : j = y ∨ j = y-1) :
        ∃ n s, squareFlux (links A) n s ≠ 0 ∧ corner3 (x,y,z) n s := by
      refine ⟨2,(i,j,z), ?_, ?_⟩
      · simpa only [prescribed,if_true] using hot
      · change z = z ∧ (x-i = 0 ∨ x-i = 1) ∧ (y-j = 0 ∨ y-j = 1)
        omega
    rintro ((hot | hot) | (hot | hot))
    · exact build x y hot (Or.inl rfl) (Or.inl rfl)
    · exact build x (y-1) hot (Or.inl rfl) (Or.inr rfl)
    · exact build (x-1) y hot (Or.inr rfl) (Or.inl rfl)
    · exact build (x-1) (y-1) hot (Or.inr rfl) (Or.inr rfl)

end Seeker.CoverageRead159
