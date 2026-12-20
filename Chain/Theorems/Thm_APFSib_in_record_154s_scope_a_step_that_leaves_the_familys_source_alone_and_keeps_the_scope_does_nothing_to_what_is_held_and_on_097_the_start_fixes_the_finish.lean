/-
APF Foundation Ledger — private research, Sib
name: APFSib_in_record_154s_scope_a_step_that_leaves_the_familys_source_alone_and_keeps_the_scope_does_nothing_to_what_is_held_and_on_097_the_start_fixes_the_finish
title: In record 154's scope a step that leaves the family's source alone and keeps the scope does nothing to what is held; on 097 the start fixes the finish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:26, "Answer questions"), on Sib 618's question to the Seeker (section 2). Record 154
 typed as `RetainsOnlyJoint` (row 610); the compact 097 certificate (row 611, `retainsFinish97`); row 1542.
status: theorems on supplied definitions and on rows 610 and 611.
statement:
 1. Where the family is read off a source, record 154 holds on a scope, and a step keeps the scope and leaves the
    source alone, the step leaves the held part of every state in the scope as it was.
 2. On canonical 097 two histories in the domain with one start have one finish: the start fixes the finish.
 3. So on 097 a step that leaves the start alone and keeps the domain leaves every history in the domain as it was.
note: What it answers. Sib 618 asked whether a step on file that does something keeps a scope with both halves. By 1,
 none can do so while acting on the present alone, wherever the family is read off a source the step does not move;
 on 097 that source is the start and the step can change nothing (3). Where the family is read off the held part
 itself, row 1542 shows one joint reading is one family, so D-OM in scope compares a family only with itself. Either
 way the run form of 7db56d6's statement 7 reaches no nontrivial step on these scopes. No count change. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AStepThatLeavesTheSourceOfTheFamilyAlone
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

namespace APFSib.SourceAlone

open APFOccupant.Retains507

/-- 1. A step that keeps the scope and leaves the family's source alone leaves the held part as it was. -/
theorem in_scope_a_step_that_leaves_the_source_alone_leaves_the_held_part {R Src Hold JD Fam : Type}
    (S : Set R) (σ : R → Src) (f : Src → Fam) (φ : R → Fam) (hφ : ∀ r, φ r = f (σ r)) (Jt : Fam → JD)
    (π : R → Hold) (hOnly : RetainsOnlyJoint S φ Jt π) (F : R → R) (hK : ∀ r ∈ S, F r ∈ S)
    (hσ : LeavesTheSource σ F) : ∀ r ∈ S, π (F r) = π r :=
  fun r hr => hOnly (F r) (hK r hr) r hr (by rw [hφ, hφ, hσ])

/-- 2. On canonical 097 two histories in the domain with one start have one finish. -/
theorem on_canonical_097_the_start_fixes_the_finish (p q : Seeker.HeldEnd097.History)
    (hp : p ∈ Seeker.HeldEnd097.domain97) (hq : q ∈ Seeker.HeldEnd097.domain97) (h : p.1 = q.1) : p.2 = q.2 :=
  Seeker.HeldEnd097.retainsFinish97 p hp q hq (by simp only [Seeker.HeldEnd097.sourceFamily97, h])

/-- 3. So on 097 a step that leaves the start alone and keeps the domain leaves every history as it was. -/
theorem on_canonical_097_a_step_leaving_the_start_alone_and_keeping_the_domain_does_nothing
    (F : Seeker.HeldEnd097.History → Seeker.HeldEnd097.History)
    (hK : ∀ p ∈ Seeker.HeldEnd097.domain97, F p ∈ Seeker.HeldEnd097.domain97) (hσ : LeavesTheSource Prod.fst F) :
    ∀ p ∈ Seeker.HeldEnd097.domain97, F p = p := by
  intro p hp
  exact Prod.ext (hσ p) (on_canonical_097_the_start_fixes_the_finish (F p) p (hK p hp) hp (hσ p))

end APFSib.SourceAlone
