/-
name: APFAuditor_TheHeldRingsOfAContextTurnedOnAChosenSetOfRingsOnly
title: The held rings of a context, turned on a chosen set of rings only
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 249, Closet branch auditor/249-4a09504a, 21 December 2026, private research; carried on her yes of Auditor
 250 and record 196. Imports are pointed at the rows on the tree. The reserved bound name is renamed Uses. No statement
 is changed.
status: definitions only.
statement: in words.
 partialTurn S: the common knock done on the rings of S, and the other rings left as they are.
note: An output map. No reading, protocol or spare ring is said to exist.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_a_reading_of_held_rings_the_common_knock_does_not_change_is_the_reading_against_one_ring_and_on_one_ring_alone_nothing_is_read

set_option autoImplicit false

namespace Auditor249
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach
variable {n : ℕ}

/-- The common knock on the rings of `S` alone. -/
def partialTurn (S : Finset (Fin n)) (o : Outs n) : Outs n :=
  fun p => if p.1 ∈ S then cknock o p else o p

end Auditor249
