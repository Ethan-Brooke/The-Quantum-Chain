/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheConeForLinkGeometryAndReceiverExecution
title: Cone in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Cone142.lean and its original source and build records.
statement: The reach in each coordinate of the original first-way flight.
-/
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne.Quarter APFPaper6.MarkGrid APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFPaper6.TwoWays

open APFOne.TicksBeforePair (site)

/-- The reach in each coordinate of the original first-way flight. -/
def radius : Nat → V3
  | 0 => site
  | n+1 => ahead (axis n) (radius n)

def inside (r p : V3) : Prop :=
  -r.x ≤ p.x ∧ p.x ≤ r.x ∧ -r.y ≤ p.y ∧ p.y ≤ r.y ∧ -r.z ≤ p.z ∧ p.z ≤ r.z

instance (r p : V3) : Decidable (inside r p) := by unfold inside; infer_instance

end Seeker.Native142
