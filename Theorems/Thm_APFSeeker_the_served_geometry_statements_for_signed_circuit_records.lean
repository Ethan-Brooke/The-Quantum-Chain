/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_served_geometry_statements_for_signed_circuit_records
title: Served geometry in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ServedGeometry140.lean and its original source and build records.
statement: Apply to any actual mark-and-second-way run, including the named served prefix in TrialField140. The first-way table can have either incidence with exactly the same original rooms at both ends.
-/
import Definitions.Def_APFSeeker_TheServedGeometryForSignedCircuitRecords

set_option autoImplicit false

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Incidence139 APFOne.TubesInSpace Seeker.TrialField140

namespace Seeker.ServedGeometry140

private theorem flatAt (n : Fin 3) (p : Place) :
    squareFlux (fun _ _ => 0) n p = 0 := by
  fin_cases n <;> rfl

/-- Every word that executes from the canonical realization of an original room
    has zero native flux on both ways at every square and cannot produce K3 there. -/
theorem canonical {g h : Ctx} (w : Word Fr g h) (x : St g) (z : StQ h)
    (run : Executes stepQO w (evenQO x) z) :
    (∀ n p, squareFlux z.1.2.1 n p = 0 ∧ squareFlux z.1.2.2 n p = 0) ∧
    ¬ K3 (squareFlux z.1.2.1) ∧ ¬ K3 (squareFlux z.1.2.2) := by
  obtain ⟨y,rfl,_⟩ :=
    (at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world w x z).mp run
  have off : ¬ K3 (squareFlux (fun _ _ => 0)) := by
    intro hk
    obtain ⟨a,ha,_⟩ := hk (0,0,0)
    exact ha.1 (flatAt a.1 a.2)
  exact ⟨fun n p => ⟨flatAt n p,flatAt n p⟩,off,off⟩

/-- Apply to any actual mark-and-second-way run, including the named served prefix
    in TrialField140. The first-way table can have either incidence with exactly
    the same original rooms at both ends. -/
theorem oppositeIncidence {g h : Ctx} (w : Word Fr g h) {x : St g} {z : St h}
    (eligible : noFirst w = true) (run : Executes step w x z) :
    (∀ L : LinksQ, Executes stepQO w (liftRoom L x) (liftRoom L z) ∧
        room (liftRoom L x) = x ∧ room (liftRoom L z) = z) ∧
    K3 (squareFlux sparse) ∧ ¬ K3 (squareFlux dense) := by
  exact ⟨fun L => ⟨liftRun w eligible L run,rfl,rfl⟩,sparseMeetsK3,denseFailsK3⟩

end Seeker.ServedGeometry140
