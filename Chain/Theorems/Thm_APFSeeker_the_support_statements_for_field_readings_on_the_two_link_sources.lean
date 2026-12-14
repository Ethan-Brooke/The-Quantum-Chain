/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_support_statements_for_field_readings_on_the_two_link_sources
title: Support in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Support144.lean and its original source and build records.
statement: The required changes cannot be confined even to a finite set of heights. This compares the two full infinite configurations, not an isolated local trial.
-/
import Definitions.Def_APFSeeker_TheSupportForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Support144

open APFOne.Quarter APFPaper6.TurnRule3

/-- Every height needs at least one genuine edge change to convert the two entire
    model configurations. Independent endpoint reference changes are already allowed. -/
theorem everyHeight (g : V3 → ZMod 4) (rev : Bool) (z : ℤ) :
    ∃ e ∈ rim z, Sides143.table true rev e.1 e.2 ≠ turnLinksAll g (Sides143.table false rev) e.1 e.2 := by
  classical
  by_contra! same
  let D : LinksQ := fun k p => Sides143.table true rev k p - turnLinksAll g (Sides143.table false rev) k p
  have h (k : Fin 3) (p : V3) (mem : (k,p) ∈ rim z) : D k p = 0 :=
    sub_eq_zero.mpr (same (k,p) mem)
  have flat : Boundary144.perimeter D z = 0 := by
    unfold Boundary144.perimeter
    repeat' rw [h _ _ (by simp [rim])]
    decide
  have conflict : (0 : ZMod 4) = 2 := flat.symm.trans (Boundary144.switch g rev z)
  exact (by decide : ¬ (0 : ZMod 4) = 2) conflict

/-- The required changes cannot be confined even to a finite set of heights.
    This compares the two full infinite configurations, not an isolated local trial. -/
theorem beyondFinite (g : V3 → ZMod 4) (rev : Bool) (layers : Finset ℤ) :
    ∃ z ∉ layers, ∃ e ∈ rim z,
      Sides143.table true rev e.1 e.2 ≠ turnLinksAll g (Sides143.table false rev) e.1 e.2 := by
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset layers
  exact ⟨z,hz,everyHeight g rev z⟩

end Seeker.Support144
