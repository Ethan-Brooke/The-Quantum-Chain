/-
name: APFSib_WhatATaskReadsOnStatesAndTheHalfTurnOfOneRingAgainstRingNought
title: What a task reads on states, and the half turn of one ring against ring 0
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 658), 21 December 2026, 22:36 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. readsTask: what a task reads on states. halfTurn: the half turn of one ring, with ring 0 left alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Theorems.Thm_APFSib_an_occupant_that_holds_every_distinction_of_its_context_makes_the_list_finite_and_paid_for_and_no_finite_family_holds_the_list_of_the_two_modulators_on_file

set_option autoImplicit false

namespace APFSib.NoneLeftOutOnTheChain

open APFPaper1.Continuation APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant APFSib.K1Finish APFSib.Basement

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

section Joint

variable {X Q : Type*} {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)}

/-- What a task reads on states. -/
def readsTask (t : Task Cont D) (x : X) : Bool := t.1 (APFB01.physicalClass Cont x)

end Joint

/-- The half turn of ring `r` against ring 0. -/
def halfTurn (n : ℕ) (r : Fin n) (x : St n) : St n :=
  ((lift ⟨1, fun _ => false, fun a => decide (a = r)⟩ : Hold (n + 1)).act x.1, x.2)

end APFSib.NoneLeftOutOnTheChain
