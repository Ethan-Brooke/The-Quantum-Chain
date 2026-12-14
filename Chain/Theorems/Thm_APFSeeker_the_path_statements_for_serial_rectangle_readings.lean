/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_path_statements_for_serial_rectangle_readings
title: Path in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Path160.lean and its original source and build records.
statement: The second pickup and second test are downstream of the actual first capture, with the same packet and link table throughout.
-/
import Theorems.Thm_APFSeeker_the_route_field_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Path160

open APFPaper1.Continuation APFOne APFOne.Quarter

open Seeker.Word160

private theorem joinRun {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    {x : StQ g} {m : StQ h} {y : StQ j}
    (a : Executes stepQO p x m) (b : Executes stepQO q m y) :
    Executes stepQO (p.append q) x y :=
  (executes_append stepQO p q x y).mpr ⟨m,a,b⟩

/-- The second pickup and second test are downstream of the actual first capture,
with the same packet and link table throughout. -/
theorem fromCut (r : Route) (k : Fin 2) (A : ℤ → ℤ → ZMod 4) (x z : StQ gTwo)
    (links : z.1.2.1 = Patterns139.links A)
    (early : Executes stepQO ((Knock132.wholeWord k).append Receiver148.toCut) x (Receiver148.cut z))
    (h : runsQO Receiver148.make (Receiver148.cut z)) :
    let t := arrived r (written z)
    Executes stepQO (toPickup r k) x t ∧ Executes stepQO (toSecond r k) x (atSecond r t) ∧
    (runsQO (make r) (atSecond r t) ↔ RouteField160.reading r (Patterns139.links A) ≠ 0) := by
  intro t
  have pickupRun : Executes stepQO (toPickup r k) x t := joinRun (first k) (transfer r)
    (joinRun _ _ early (firstMake _ h)) (transferRuns r (written z))
  have hp := RouteField160.opens r (Receiver148.cut z) h
  exact ⟨pickupRun,joinRun (toPickup r k) (scan r) pickupRun (scanRuns r _ hp),
    RouteField160.guarded r A _ ((RouteField160.sameLinks r z).trans links) hp⟩

end Seeker.Path160
