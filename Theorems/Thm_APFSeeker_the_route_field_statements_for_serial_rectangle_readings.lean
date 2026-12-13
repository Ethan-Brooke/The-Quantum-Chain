/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_route_field_statements_for_serial_rectangle_readings
title: Route field in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, RouteField160.lean and its original source and build records.
statement: Establishes route field results for serial rectangle readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheRouteFieldForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.RouteField160

open APFPaper1.Continuation APFPaper6 APFOne APFOne.Quarter

open Seeker.Word160

open Seeker.Trial142 (context tick reached)

theorem opens (r : Route) (s : StQ (context 13)) (h : runsQO Receiver148.make s) :
    runsQO (pick r) (arrived r (actQO Receiver148.make s)) := by
  cases r with
  | near => exact Pickup160.nextOpen s h
  | across => exact BandPickup160.nextBandOpen s h

private theorem tickField (n : Nat) (s : StQ (context n)) :
    (actQO (tick n) s).1.1.2 = APFSib.Links.tickFirstThrough (Trial142.clock n+1)
      (s.1.2.1 (Trial142.clock n+1)) s.1.1.2 := rfl

private theorem tickLinks (n : Nat) (s : StQ (context n)) :
    (actQO (tick n) s).1.2.1 = s.1.2.1 := rfl

theorem sampleField (r : Route) (s : StQ (context 14)) :
    (atSecond r s).1.1.2 = Translate160.fiveAt (pickup r) s.1.2.1 s.1.1.2 := by
  simp only [atSecond,tickField,tickLinks]
  rfl

theorem sameLinks (r : Route) (z : StQ gTwo) :
    (arrived r (written z)).1.2.1 = z.1.2.1 := by
  have h := congrArg Prod.fst (Trial142.carried 8 z).2.2
  cases r <;> exact h

theorem guarded (r : Route) (A : ℤ → ℤ → ZMod 4) (s : StQ (context 14))
    (links : s.1.2.1 = Patterns139.links A) (active : runsQO (pick r) s) :
    runsQO (make r) (atSecond r s) ↔ reading r (Patterns139.links A) ≠ 0 := by
  change TwoWaysGrid.openFirstAt (detector r) false (atSecond r s).1.1.2 ↔ _
  rw [sampleField,links]
  cases r with
  | near => exact (Translate160.relocatedReads A s.1.1.2).trans (and_iff_right active)
  | across => exact (Adjacent160.relocatedReads A s.1.1.2).trans (and_iff_right active)

end Seeker.RouteField160
