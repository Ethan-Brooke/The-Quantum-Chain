/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_the_field_statements_for_matched_flights_and_remote_reception
title: Field in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Field153.lean and its original source and build records.
statement: A native grid-only continuation, including every intermediate guard, can reach each prescribed grid endpoint from one of two equal grids iff it can reach that same grid from the other. Each execution keeps its own old mark state.
-/
import Theorems.Thm_APFSeeker_the_far_signal_statements_for_source_and_receiving_circuit
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

open APFPaper1.Continuation APFOne

namespace Seeker.Field153

/-- Direct restatement of the all-word invariant from packet 138. -/
theorem commonWord {g h : Ctx} (w : Word Fr g h)
    {x y : St g} {u v : St h} (same : x.1 = y.1)
    (leftRun : Executes step w x u) (rightRun : Executes step w y v) : u.1 = v.1 :=
  WordGrid138.sameGrid w same leftRun rightRun

/-- The same continuation and the same read of its final grid agree on the
zero- and one-knock trial-152 launches whenever both continuations execute. -/
theorem namedRead {h : Ctx} (n : Fin 4) (w : Word Fr gTwo h)
    {u v : St h} (leftRun : Executes step w (Signal152.before n false) u)
    (rightRun : Executes step w (Signal152.before n true) v)
    {A : Type*} (read : APFPaper6.TiedGrid.St → A) : read u.1 = read v.1 := by
  exact congrArg read (commonWord w
    ((FarSignal152.launchGrid n false).trans (FarSignal152.launchGrid n true).symm)
    leftRun rightRun)

/-- A native grid-only continuation, including every intermediate guard, can
reach each prescribed grid endpoint from one of two equal grids iff it can reach
that same grid from the other. Each execution keeps its own old mark state. -/
theorem gridTest {a a' : GCtx} {b : MCtx} (test : Word APFPaper6.TiedGrid.Fr a a')
    {x y : St (a, b)} (same : x.1 = y.1) (z : APFPaper6.TiedGrid.St) :
    Executes step (liftGrid b test) x (z, x.2) ↔
    Executes step (liftGrid b test) y (z, y.2) := by
  rw [a_grid_word_runs_in_the_one_world_exactly_as_alone b test x.2 x.1,
      a_grid_word_runs_in_the_one_world_exactly_as_alone b test y.2 y.1, same]
  simp

end Seeker.Field153
