/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_halfspace_statements_for_link_geometry_and_receiver_execution
title: Halfspace in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Halfspace142.lean and its original source and build records.
statement: If at most h upward steps can have occurred on a contributing path, changing links strictly above y=h changes no part of its terminal joint.
-/
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne.Quarter APFPaper6.MarkGrid APFPaper6.TurnRule3

private theorem pastY (i : Fin 3) (r p : V3) (b : ℤ)
    (h : p.y + (ahead i r).y ≤ b) :
    (behind i p).y + r.y ≤ b ∧ (ahead i p).y + r.y ≤ b := by
  fin_cases i <;> simp only [ahead,behind] at * <;> omega

private theorem below (i : Fin 3) (p : V3) : (behind i p).y ≤ p.y := by
  fin_cases i <;> simp only [behind] <;> omega

/-- If at most h upward steps can have occurred on a contributing path, changing
    links strictly above y=h changes no part of its terminal joint. -/
theorem halfSpace (L R : LinksQ) (h : ℤ)
    (agree : ∀ i (p : V3), p.y ≤ h → L i p = R i p) (n : Nat) (p : V3)
    (guard : p.y + (radius n).y ≤ 2*h) : value L n p = value R n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases reach : inside (radius (n+1)) p
    · have py : p.y ≤ h := by
        have upper := reach.2.2.2.1
        omega
      have ⟨hb,ha⟩ := pastY (axis n) (radius n) p (2*h) guard
      change combine _ _ (value L n _) (value L n _) = combine _ _ (value R n _) (value R n _)
      rw [agree _ _ (le_trans (below _ _) py), agree _ _ py, ih _ hb, ih _ ha]
    · rw [outside L _ _ reach, outside R _ _ reach]

theorem shallowTwenty (L R : LinksQ)
    (agree : ∀ i (p : V3), p.y ≤ 1 → L i p = R i p) :
    value L 20 ⟨0,-5,-5⟩ = value R 20 ⟨0,-5,-5⟩ :=
  halfSpace L R 1 agree _ _ (by decide +kernel)

end Seeker.Native142
