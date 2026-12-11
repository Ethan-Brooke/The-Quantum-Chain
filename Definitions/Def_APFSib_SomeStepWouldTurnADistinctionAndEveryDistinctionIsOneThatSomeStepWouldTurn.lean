/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_SomeStepWouldTurnADistinctionAndEveryDistinctionIsOneThatSomeStepWouldTurn
title: Some step would turn a distinction, and every distinction is one that some step would turn
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's ruling record of calls 74 to 90 (2026-12-02): record 86, a
 perturbation is a step of the world that the context has; record 88, the class is every step of the world
 other than the protocol's own; record 89, every enforceable distinction is one that some step would turn,
 "to enforce is to do work". FOUNDATION_INPUTS, B02: "A distinction is a finite, enforceable separator of
 continuation profiles." The builder's MaintainsAgainst of 2026-11-25 (APFPaper1.Enforce). CHAIN, version 2,
 section 7, form (b).
status: A typing by this seat of a reading the author has ruled. The reading is in no declared form and is not
 installed. The steps, the held states and the family of distinctions are SUPPLIED as data: nothing here says
 which maps are the steps of a context of the inputs.
statement: in words. Defined: SomeStepWouldTurn: Some step would turn the distinction. Some step of the class
 turns its side over at a held state. Record 89, said of one distinction.
 EveryDistinctionIsOneThatSomeStepWouldTurn: Every distinction is one that some step would turn. B02's first
 sentence under the reading of records 86 to 89, said of a family of distinctions.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace APFSib.Enforceable

/-- **Some step would turn the distinction.** Some step of the class turns its side over at a held state.
Record 89, said of one distinction. -/
def SomeStepWouldTurn {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool) : Prop :=
  ∃ t ∈ steps, ∃ x, held x ∧ d (t x) ≠ d x

/-- **Every distinction is one that some step would turn.** B02's first sentence under the reading of
records 86 to 89, said of a family of distinctions. -/
def EveryDistinctionIsOneThatSomeStepWouldTurn {X : Type*} (steps : Set (X → X)) (held : X → Prop)
    (dist : Set (X → Bool)) : Prop :=
  ∀ d ∈ dist, SomeStepWouldTurn steps held d

end APFSib.Enforceable
