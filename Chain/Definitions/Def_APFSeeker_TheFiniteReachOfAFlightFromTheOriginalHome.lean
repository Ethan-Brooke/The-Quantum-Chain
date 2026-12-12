/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheFiniteReachOfAFlightFromTheOriginalHome
title: Evaluation of the original impulse on its finite reachable region
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: Clip only the cells outside the displacement bound at each finite flight. The proof of equality uses the original update rule.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight

set_option autoImplicit false
open APFPaper6.TurnRule3 Seeker.FlightSymbol

namespace Seeker.Reuse116

def inBox (n : ℕ) (p : V3) : Prop :=
  -(n:ℤ) ≤ p.x ∧ p.x ≤ n ∧ -(n:ℤ) ≤ p.y ∧ p.y ≤ n ∧ -(n:ℤ) ≤ p.z ∧ p.z ≤ n

instance (n : ℕ) (p : V3) : Decidable (inBox n p) := by unfold inBox; infer_instance

def clipped : ℕ → Slice
  | 0 => impulse false
  | n+1 => fun p => if inBox (n+1) p then advance (clipped n) p else ⟨0,0,0,0⟩

def sample (n : ℕ) : ℤ × ℤ :=
  let s := clipped n APFOne.TicksBeforePair.site
  (s.r,s.x)

end Seeker.Reuse116
