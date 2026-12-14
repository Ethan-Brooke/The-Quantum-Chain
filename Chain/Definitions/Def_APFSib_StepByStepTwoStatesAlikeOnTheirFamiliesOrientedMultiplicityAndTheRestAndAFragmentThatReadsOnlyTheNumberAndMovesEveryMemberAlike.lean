/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_StepByStepTwoStatesAlikeOnTheirFamiliesOrientedMultiplicityAndTheRestAndAFragmentThatReadsOnlyTheNumberAndMovesEveryMemberAlike
title: Step by step: two states alike on their families' oriented multiplicity and the rest, and a fragment that
 reads only the number and moves every member alike
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 15:04: "Continuation profiles can change based on changes in other
 continuation profiles…. This must therefore be true of families too", and 15:15 "Yes" to typing the step-by-step
 route. Used: the continuation words (APFPaper1.Continuation: Word, Executes); the any-rings occupant; oriented
 multiplicity; this packet's twenty-third file (Move, runMoves). Basis line: built against master 4612d19, BASIS
 58; bears on call 7 and on row 538's record premise; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. A sector S of raw states in each context, each read as a family (famOf) and a rest (restOf).
 1. (OneOMAlike) Two states of the sector alike on their families' oriented multiplicity and on the rest.
 2. (ReadsOnlyTheNumber) A fragment that, on the sector, runs exactly when a guard of the family's number and the
    rest holds; does one run of the occupant's moves to every member alike (F1's shape); changes the rest by a
    function of the rest; and stays in the sector.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheReadoutARunOfTheOccupantsMovesAWordReadByMovesOnASectorAndWordsAlikeOnOneOrientedMultiplicityOrUnderNumberKeepingRuns
import Definitions.Def_APFPaper1_ContinuationWords

set_option autoImplicit false

namespace APFSib.MobiusOccupant.StepByStep

open APFPaper1.Continuation APFOriented APFOccupant.AnyRings APFSib.MobiusOccupant.Readout

variable {Context : Type*} {Raw : Context → Type*} {Rest : Context → Type*} {n : ℕ}

/-- 1. Two states of the sector alike on their families' oriented multiplicity and on the rest. -/
def OneOMAlike (S : ∀ g, Raw g → Prop) (famOf : ∀ g, Raw g → FamilyN n) (restOf : ∀ g, Raw g → Rest g)
    (g : Context) (x x' : Raw g) : Prop :=
  S g x ∧ S g x' ∧ restOf g x = restOf g x' ∧ omult oppN (tallyN (famOf g x)) = omult oppN (tallyN (famOf g x'))

/-- 2. A fragment that reads only the number and the rest, and moves every member alike. -/
def ReadsOnlyTheNumber {Frag : Context → Context → Type*} (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (S : ∀ g, Raw g → Prop) (famOf : ∀ g, Raw g → FamilyN n) (restOf : ∀ g, Raw g → Rest g) {g h : Context}
    (f : Frag g h) : Prop :=
  ∃ (run : List (Move n)) (G : (Fin n → GaussianInt) → Rest g → Prop) (T : Rest g → Rest h),
    ∀ x, S g x →
      ((∃ y, step g h f x y) ↔ G (numN (tallyN (famOf g x))) (restOf g x)) ∧
      ∀ y, step g h f x y → S h y ∧ famOf h y = (famOf g x).map (runMoves run) ∧ restOf h y = T (restOf g x)

end APFSib.MobiusOccupant.StepByStep
