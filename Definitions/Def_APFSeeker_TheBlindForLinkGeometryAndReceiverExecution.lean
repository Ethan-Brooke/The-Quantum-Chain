/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheBlindForLinkGeometryAndReceiverExecution
title: Blind in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Blind142.lean and its original source and build records.
statement: One entry in the receiver's observation relation, indexed by the actual typed suffix and its exact projected endpoint, with the whole prefix paid.
-/
import Theorems.Thm_APFSeeker_the_local_loop_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Blind142

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.TubesInSpace (closure)

open APFOne.TilingUnderH (K)

open APFOccupant.LocalHalfTurn (SameLoop)

open Seeker.TrialField140 (liftRoom noFirst setFirst)

open Seeker.ServedGeometry140 (room)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

open Seeker.LocalLoop141 (serves reachedTurns)

open Seeker.Incidence139 (squareFlux)

/-- One entry in the receiver's observation relation, indexed by the actual
typed suffix and its exact projected endpoint, with the whole prefix paid. -/
def PaidProfile := (h : Ctx) → Word Fr gTwo h → St h → Prop

def paidProfile (C : NNReal) (b : Bool) (k : Fin 2) (L : LinksQ) : PaidProfile :=
  fun h v y =>
    let x := start site b named83
    let z := Knock132.after k (afterService89 named83)
    noFirst v = true ∧
    InClassQO C gTwo (liftRoom L x) ⟨h,(Knock132.wholeWord k).append v⟩ ∧
    ∃ t, Executes stepQO v (liftRoom L z) t ∧ room t = y

end Seeker.Blind142
