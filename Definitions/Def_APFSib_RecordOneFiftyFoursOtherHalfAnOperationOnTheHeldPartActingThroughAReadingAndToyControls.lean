/-
APF Foundation Ledger — private research, Sib
name: APFSib_RecordOneFiftyFoursOtherHalfAnOperationOnTheHeldPartActingThroughAReadingAndToyControls
title: Record 154's other half, an operation on the held part, acting through a reading, and toy controls
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:13, "Yes", to testing in Lean whether, inside RetainsOnlyJoint's scope, every operation
 on held states acts through the joint reading). Record 154 as typed (`RetainsOnlyJoint`, row 610); Builder 537 to
 539 (record 154 passes Sib 617's test (a)); row 2279 (the step that acts through the number).
status: definitions only.
statement: Supplied definitions, on a set S of raw states with record 154's split: a family map φ, a joint reading Jt,
 a held part π.
 1. RetainsTheJoint: on S, two states with one held part have one joint reading (the held part keeps the joint
    reading). With `RetainsOnlyJoint` it makes the held part and the joint reading tell the same states apart.
 2. ActsOnTheHeldPart F: on S, the held part after F is read off the held part before.
 3. KeepsTheDomain F: F takes S into S.
 4. ActsThrough N F: on S, states of one N go to states of one N.
 5. runOps: a run of operations, the last listed applied last.
 6. Toy controls on three states: toyN, toyNumber, toyF, toyG.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Set.Defs
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.ScopeSteps

variable {R Hold JD Fam : Type}

/-- 1. On `S`, two states with one held part have one joint reading. -/
def RetainsTheJoint (S : Set R) (φ : R → Fam) (Jt : Fam → JD) (π : R → Hold) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, π r = π r' → Jt (φ r) = Jt (φ r')

/-- 2. On `S`, the held part after `F` is read off the held part before. -/
def ActsOnTheHeldPart (S : Set R) (π : R → Hold) (F : R → R) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, π r = π r' → π (F r) = π (F r')

/-- 3. `F` takes `S` into `S`. -/
def KeepsTheDomain (S : Set R) (F : R → R) : Prop := ∀ r ∈ S, F r ∈ S

/-- 4. On `S`, states of one `N` go to states of one `N`. -/
def ActsThrough {β : Type} (S : Set R) (N : R → β) (F : R → R) : Prop :=
  ∀ r ∈ S, ∀ r' ∈ S, N r = N r' → N (F r) = N (F r')

/-- 5. A run of operations, the last listed applied last. -/
def runOps (ops : List (R → R)) (r : R) : R := ops.foldr (fun F x => F x) r

/-- 6. Toy: a reading on three states, the first two alike. -/
def toyN : Fin 3 → ℕ := ![0, 0, 1]

/-- 6. Toy: an exact number on three states, the first and the last alike. -/
def toyNumber : Fin 3 → ℕ := ![0, 1, 0]

/-- 6. Toy: an operation sending the second state to the third. -/
def toyF : Fin 3 → Fin 3 := ![0, 2, 2]

/-- 6. Toy: an operation sending the first state to the second. -/
def toyG : Fin 3 → Fin 3 := ![1, 1, 2]

end APFSib.ScopeSteps
