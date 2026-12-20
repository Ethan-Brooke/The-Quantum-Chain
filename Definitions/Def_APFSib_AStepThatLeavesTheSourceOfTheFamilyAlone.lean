/-
APF Foundation Ledger — private research, Sib
name: APFSib_AStepThatLeavesTheSourceOfTheFamilyAlone
title: A step that leaves the source of the family alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:26, "Answer questions"), on the questions of Sib 618: section 2's, whether a step on
 file that does something keeps a scope with both halves of record 154. Row 1542 (Sib: superposition in scope needs a
 family read off a source the held part does not keep); record 202 (in 097 later words are covered by locality).
status: definitions only.
statement: Supplied definition.
 1. LeavesTheSource σ F: F leaves σ, the source the family is read off, as it was. On 097 the source is the start
    room of a history; a step that acts on the present and not on the past leaves it alone.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/

set_option autoImplicit false

namespace APFSib.SourceAlone

/-- 1. `F` leaves the source `σ` as it was. -/
def LeavesTheSource {R Src : Type} (σ : R → Src) (F : R → R) : Prop := ∀ r, σ (F r) = σ r

end APFSib.SourceAlone
