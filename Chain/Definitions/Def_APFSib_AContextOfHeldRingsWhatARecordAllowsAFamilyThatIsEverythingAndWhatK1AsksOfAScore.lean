/-
name: APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore
title: A context of held rings, what a record allows, a family that is everything, and what K1 asks of a score
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. IsHeldRings: a ring's ways are what tells its held states apart, and the state after the common knock is the same object.
 2. allowsMarked: the states that read a carried distinction marked. IsEverything: the family holds every tested distinction.
 3. MeetsK1: what K1 asks of a score, typed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept
import Definitions.Def_APFB06_JointByTheTie
import Theorems.Thm_APFAuditor_K1_on_the_occupants_own_protocol_where_the_outputs_are_tested_members_of_its_family_and_the_holds_keep_the_table_on_its_own_records

set_option autoImplicit false

namespace APFSib.K1Finish

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence

section Rings

variable {X Q : Type*}

/-- A context is held rings. `told`: a ring's ways are what tells its held states apart (P5). `common`: the state
after the common knock is the same object, since no record tells the two apart (P1, with P2's "it respects the common
knock"; record 177). -/
structure IsHeldRings (Cont : X → Q → Prop) (D : Set (APFB01.PhysicalState Cont → Bool)) {N : ℕ}
    (rings : X → Outs N) : Prop where
  told : ∀ x y, rings x = rings y → ∀ t ∈ D, t (APFB01.physicalClass Cont x) = t (APFB01.physicalClass Cont y)
  common : ∀ x, ∃ y, rings y = cknock (rings x) ∧ APFB01.physicalClass Cont y = APFB01.physicalClass Cont x

variable {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)} {N n : ℕ}

/-- What the record of a carried distinction allows: the states that read it marked. -/
def allowsMarked (t : Task Cont D) (x : X) : Prop := t.1 (APFB01.physicalClass Cont x) = true

end Rings

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- The occupant's distinctions are everything its context distinguishes, the list of B02 (the author's ruling of 16
November, call 1; B06's terms): its family holds every tested distinction of its context. -/
def IsEverything {X Q : Type*} {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)}
    (tested : Task Cont D → Prop) (a : OriginalAlignment Cont D) : Prop :=
  ∀ t, tested t → t ∈ a.carried

/-- What K1 asks of a score, typed (Paper 5 Supplement v7.33): it is `c` times the occupant's score; bilinear;
nondegenerate; its diagonal nonnegative and nought only at nought; the score of completed words is its pairing; and the
exchange of the two boundary roles is the identity. -/
def MeetsK1 {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ) (c : ℝ) : Prop :=
  (∀ e q : Fin n → ℂ, F e q = c * score e q) ∧ IsBilinear F ∧ IsNondegenerate F ∧
    FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    (∀ r, Linearizes (fun v w => c * wordScore r v w) (runClass r) (runClass r) F) ∧
    ∀ (r : Fin n) (θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)), (∀ w, θ (runClass r w) = runClass r w) →
      θ = LinearEquiv.refl ℝ (Fin n → ℂ)

end Form

end APFSib.K1Finish
