/-
name: APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
title: A family walked back, one family after another, a loop against its reference, and the turn it makes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. back, then_: a family walked back, member by member; and one family after another.
 2. IsLoop: the family and then its walk back, either way about, are one to every completed score with L times L runs that do nothing. LoopNum: the
    same said of the family's number.
 3. turnOf: the family's number over L.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- A family of closed runs walked back, member by member. -/
def back (S : List (List (RMove n))) : List (List (RMove n)) := S.map rwalkBack

/-- One family after another. -/
def then_ (S S' : List (List (RMove n))) : List (List (RMove n)) := through S' S [[]]

/-- **A loop against `L`:** the family and then its walk back, either way about, are one to every completed score with
`L * L` runs that do nothing. -/
def IsLoop (eps : ℝ) (T : Outs n → List (Hold n)) (L : ℕ) (S : List (List (RMove n))) : Prop :=
  1 ≤ L ∧ StrongEq eps T (then_ S (back S)) (reference n (L * L)) ∧ StrongEq eps T (then_ (back S) S) (reference n (L * L))

/-- The same, said of the family's number. -/
def LoopNum (L : ℕ) (S : List (List (RMove n))) : Prop := 1 ≤ L ∧ (runNum S)ᴴ * runNum S = ((L : ℝ) * L) • 1

/-- What a loop does, with its reference taken out. -/
noncomputable def turnOf (L : ℕ) (S : List (List (RMove n))) : Matrix (Fin n) (Fin n) ℂ := ((L : ℝ)⁻¹) • runNum S

end APFSib.K3OnTheOccupant
