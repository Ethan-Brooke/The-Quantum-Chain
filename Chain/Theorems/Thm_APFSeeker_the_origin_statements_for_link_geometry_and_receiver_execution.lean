/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_origin_statements_for_link_geometry_and_receiver_execution
title: Origin in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Origin142.lean and its original source and build records.
statement: On the sheared input, running any legal native word, including the original full B06 service or a later probe, cannot produce the unturned-flank law.
-/
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Origin142

open APFOne APFOne.Quarter APFPaper1.Continuation

private theorem stationary {g h : Ctx} (f : Fr g h) (x : StQ g) :
    (actQO f x).1.2 = x.1.2 := by
  cases f with
  | grid _ a => cases a <;> rfl
  | marks => rfl
  | knockBoth => rfl

/-- Physical field amplitudes and recorded bits can evolve. The two native link
tables are literal invariants of every executed word. -/
theorem keepsLinks {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) : y.1.2 = x.1.2 := by
  induction w with
  | nil => cases run; rfl
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,later⟩ := run
    exact (ih later).trans (stationary f _)

/-- On the sheared input, running any legal native word, including the original
full B06 service or a later probe, cannot produce the unturned-flank law. -/
theorem shearPersists {g h : Ctx} (w : Word Fr g h) (s : St g) {y : StQ h}
    (run : Executes stepQO w (TrialField140.liftRoom (Geometry142.link true) s) y) :
    APFOne.TubesInSpace.K3 (Incidence139.squareFlux y.1.2.1) ∧
    APFOne.TubesInSpace.closure (Incidence139.squareFlux y.1.2.1) ∧
    ¬ Flank142.alike (Rect616.planeTurns y.1.2.1 0) := by
  have eq : y.1.2.1 = Geometry142.link true := congrArg Prod.fst (keepsLinks w run)
  rw [eq]
  exact ⟨Models142.shear.1,Models142.shear.2.1,Models142.shear.2.2.2⟩

end Seeker.Origin142
