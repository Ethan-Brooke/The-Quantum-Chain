/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_OriginalCoupledKnockWord
title: Repeated native coupled knocks on the original two-cell occupant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word execution and cost. The original two-cell keeper and Sib's original re-entry proof, atom pass 5.
status: Scoped original-world result.
statement: Defines the typed word of n coupled knocks with the empty suffix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)

namespace Seeker.Knock370

/-- The existing native knock recursion with no later fragment. -/
def word (n : ℕ) : Word Fr gTwo gTwo := afterKnocks n (.nil gTwo)

end Seeker.Knock370
