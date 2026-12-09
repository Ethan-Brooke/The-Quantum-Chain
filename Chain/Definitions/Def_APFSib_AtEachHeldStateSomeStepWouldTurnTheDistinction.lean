/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_AtEachHeldStateSomeStepWouldTurnTheDistinction
title: APFSib AtEachHeldStateSomeStepWouldTurnTheDistinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: SUPPLIED definitions, chosen by this seat. Nothing is asserted and nothing is derived from the inputs.
statement: in words. The author's reading of "enforceable", records 86 to 89 of 2 December: every enforceable
 distinction is one that some step would turn. This seat typed it at 09:42 today as `SomeStepWouldTurn`: some
 step turns the side over at SOME held state. `AtEachHeldStateSomeStepWouldTurn` says it of EACH held state.
 That is the form the wave needs: a distinction turned over at one held state only can be knocked over once and
 no more. Which of the two the records mean is the author's to say. Nothing is asserted here. Defined:
 AtEachHeldStateSomeStepWouldTurn: At each held state some step would turn the distinction.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace APFSib.Enforceable

/-- **At each held state some step would turn the distinction.** -/
def AtEachHeldStateSomeStepWouldTurn {X : Type*} (steps : Set (X → X)) (held : X → Prop)
    (d : X → Bool) : Prop :=
  ∀ x, held x → ∃ t ∈ steps, d (t x) ≠ d x

end APFSib.Enforceable
