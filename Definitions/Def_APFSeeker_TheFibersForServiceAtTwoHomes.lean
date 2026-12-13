/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheFibersForServiceAtTwoHomes
title: Fibers in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Fibers145.lean and its original source and build records.
statement: All three formal endpoints occupy the very same one-i fiber.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOccupant.TwoOccupants (Joint knockA knockB oneI oneI_agrees knocks_square_to_minus_and_commute)

open Seeker.Pair083 (named83)

open Seeker.Owner145

namespace Seeker.Fibers145

/-- Representatives for both laps on the first, one on each, and both on the second. -/
def laps : Fin 3 → Bool × Bool := ![(true,true),(true,false),(false,false)]

/-- Each experiment starts at the same original launch. The offers are separate suffixes. -/
def offered (p : Fin 3) (far : Bool) : Word Fr gTwo gTwo :=
  let (a,d) := laps p
  if far then farWord a d else homeWord a d

def chart (p : Fin 3) (far : Bool) : Bool :=
  if far then decide (p = 0) else decide (p ≠ 1)

/-- All three formal endpoints occupy the very same one-i fiber. -/
def endpoint (p : Fin 3) (z : GaussianInt) : Joint :=
  let (a,d) := laps p
  (if d then knockA else knockB) ((if a then knockA else knockB) (oneI z))

end Seeker.Fibers145
