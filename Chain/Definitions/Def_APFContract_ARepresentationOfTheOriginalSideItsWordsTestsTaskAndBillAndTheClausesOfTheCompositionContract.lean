/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFContract_ARepresentationOfTheOriginalSideItsWordsTestsTaskAndBillAndTheClausesOfTheCompositionContract
title: A representation of the original side, its words, tests, task and bill, and the clauses of the composition
 contract
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; FOUNDATION_INPUTS is installed at 2026-12-08.1, and
 no declared form of an input is consumed here)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 21:32 Pacific: "lets do the occupant diff - thats
 approved. take piece 2 as proposed also". Piece 2 is the Auditor's target 2 (route assessment of 2026-12-08,
 section "Concrete next implications"): "expose a small reusable composition contract ... require an action
 correspondence for original words, all-test factorization, separation where needed, and preservation of the
 actual carried task and bill. Compose with B01 only after those facts are supplied. Keep unspecified physical
 detail symbolic." Relayed through the author's word; not a ruling.
status: SUPPLIED definitions. Every type is a parameter: nothing about the original occupant is chosen here.
statement: in words.
 1. (Original) The original side: objects, words that act on them, tests that read them (true or false), the
    task an object carries, and the bill of a word at an object.
 2. (Representation) A representation of it: a map of objects to representatives, an action of each word on
    representatives, and the task and bill read on representatives.
 3. (Profile) The test profile of an object: what every test reads of it.
 4. (ActionCorrespondence) Representing then acting is acting then representing, for every word and object.
 5. (AllTestFactorization) Every test reads an object only through its representative.
 6. (Separation) Objects of one test profile have one representative.
 7. (TaskPreserved, BillPreserved) The task, and the bill of every word, are read off the representative.
 8. (B01Original) B01 said of the original side: objects of one test profile are one object.
 9. (Contract) The four clauses that do not involve B01: action correspondence, all-test factorization, task
    and bill preserved. Separation is kept apart, as a clause used only where an exact representation is
    claimed.
note: What it is for. The seven ends take two premises about the original occupant as rulings: that its records
 factor through the counts of a family (call 6, with call 3 for the sign), and B01 read for records (call 7).
 This contract says what a representation of the original side must be shown to do before an end is used of it.
 Each clause is a proposition about a supplied representation; none is assumed true of any. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Basic

set_option autoImplicit false

namespace APFContract

/-- 1. The original side: objects `O`, words `W` acting on them, tests `T` reading them, a task in `τ` and a
bill in `β`. -/
structure Original (O W T τ β : Type*) where
  act : W → O → O
  test : T → O → Bool
  task : O → τ
  bill : W → O → β

/-- 2. A representation of the original side in `R`. -/
structure Representation (O W τ β R : Type*) where
  rep : O → R
  actR : W → R → R
  taskR : R → τ
  billR : W → R → β

variable {O W T τ β R : Type*}

/-- 3. The test profile of an object. -/
def Profile (S : Original O W T τ β) (o : O) : T → Bool := fun t => S.test t o

/-- 4. Representing then acting is acting then representing. -/
def ActionCorrespondence (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ∀ w o, Rp.rep (S.act w o) = Rp.actR w (Rp.rep o)

/-- 5. Every test reads an object only through its representative. -/
def AllTestFactorization (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ∀ t, ∃ f : R → Bool, ∀ o, S.test t o = f (Rp.rep o)

/-- 6. Objects of one test profile have one representative. -/
def Separation (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ∀ o o', Profile S o = Profile S o' → Rp.rep o = Rp.rep o'

/-- 7a. The task is read off the representative. -/
def TaskPreserved (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ∀ o, S.task o = Rp.taskR (Rp.rep o)

/-- 7b. The bill of every word is read off the representative. -/
def BillPreserved (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ∀ w o, S.bill w o = Rp.billR w (Rp.rep o)

/-- 8. B01 said of the original side: objects of one test profile are one object. -/
def B01Original (S : Original O W T τ β) : Prop :=
  ∀ o o', Profile S o = Profile S o' → o = o'

/-- 9. The contract: action correspondence, all-test factorization, task and bill preserved. -/
def Contract (S : Original O W T τ β) (Rp : Representation O W τ β R) : Prop :=
  ActionCorrespondence S Rp ∧ AllTestFactorization S Rp ∧ TaskPreserved S Rp ∧ BillPreserved S Rp

end APFContract
