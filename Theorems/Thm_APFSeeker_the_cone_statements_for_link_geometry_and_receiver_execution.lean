/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution
title: Cone in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Cone142.lean and its original source and build records.
statement: The certificate names both predecessors before comparing their fields, so a coordinate calculation never unfolds the earlier wave.
-/
import Definitions.Def_APFSeeker_TheConeForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne.Quarter APFPaper6.MarkGrid APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFPaper6.TwoWays

open APFOne.TicksBeforePair (site)

private theorem predecessors (i : Fin 3) (r p : V3) (h : ¬inside (ahead i r) p) :
    ¬inside r (behind i p) ∧ ¬inside r (ahead i p) := by
  fin_cases i <;> simp only [ahead, behind, inside] at * <;> omega

theorem outside (L : LinksQ) (n : Nat) (p : V3) (h : ¬inside (radius n) p) :
    value L n p = zeroJ := by
  induction n generalizing p with
  | zero =>
    have e : p ≠ site := by rintro rfl; exact h (by decide)
    simp [value, seed, e]
  | succ n ih =>
    have ⟨hb, ha⟩ := predecessors (axis n) (radius n) p h
    change combine _ _ (value L n _) (value L n _) = zeroJ
    rw [ih _ hb, ih _ ha, zeroCombine]

theorem atStep (L : LinksQ) (n : Nat) (p : V3) {u v w : Joint2}
    (a : value L n (behind (axis n) p) = u)
    (b : value L n (ahead (axis n) p) = v)
    (calcStep : combine (L (axis n) (behind (axis n) p)) (-(L (axis n) p)) u v = w) :
    value L (n+1) p = w := by
  change combine _ _ (value L n _) (value L n _) = _
  rw [a,b]; exact calcStep

/-- The certificate names both predecessors before comparing their fields, so a
    coordinate calculation never unfolds the earlier wave. -/
theorem atNamed (L : LinksQ) (n : Nat) (p lo hi : V3) (u v w : Joint2)
    (elo : behind (axis n) p = lo) (ehi : ahead (axis n) p = hi)
    (a : value L n lo = u) (b : value L n hi = v)
    (calcStep : combine (L (axis n) lo) (-L (axis n) p) u v = w) :
    value L (n+1) p = w := by
  subst lo; subst hi
  exact atStep L n p a b calcStep

end Seeker.Native142
