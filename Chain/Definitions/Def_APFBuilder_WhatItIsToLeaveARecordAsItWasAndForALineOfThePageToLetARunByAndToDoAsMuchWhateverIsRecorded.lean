/-
name: APFBuilder_WhatItIsToLeaveARecordAsItWasAndForALineOfThePageToLetARunByAndToDoAsMuchWhateverIsRecorded
title: What it is to leave a record as it was and for a line of the page to let a run by and to do as much whatever is recorded
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: LeavesIt, LetBy, turns, EachTurns, DoesAsMuch, Real', allBut, marked₁, ownLine, asked. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more

set_option autoImplicit false

namespace APFBuilder.OnceARecordIsKept

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant (outerOf rho outerOf_ends Kept)

open APFSib.EveryContext APFSib.AnyContext APFSib.StandsFor

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings phases_data ph_on outOf_crossed crossed)

open APFSib.TheMoverDrawn (Name on Out runs doesTo twoMovers outOf)

open APFBuilder.TheBookDrawn (held Touches)

open scoped ComplexOrder

variable {n : ℕ} {F : Context n}

/-- a run of the context's own leaves what is recorded as it was, whatever the rings read. It is the strict rule of record 271, of a completed run -/
def LeavesIt (K : Finset (Rd n)) (u : Own F) : Prop := ∀ x, ∀ o ∈ K, F.reads (F.run u.steps x) o = F.reads x o

/-- the page lets the run by while the records `K` stand: none of its lines is held back -/
def LetBy (K : Finset (Rd n)) (u : DataRun n) : Prop := ∀ ℓ ∈ u.lines, held K ℓ = false

/-- turns of single rings, so many quarters each -/
noncomputable def turns (d : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun r => Complex.I ^ d r

/-- **each ring can be turned by itself:** some run of the context's own turns that ring a quarter and does nothing else -/
def EachTurns (F : Context n) : Prop := ∀ r, ∃ w ∈ holdsIn F, ract w = D r

/-- **While the records `K` stand, the context does as much as the page:** every measurement made of runs that the page lets by has a match made of runs of the context's own that leave the
records as they are -/
def DoesAsMuch (F : Context n) (K : Finset (Rd n)) : Prop :=
  ∀ (m : ℕ) (M' : Fin m → APFSib.Lines.Ev n), (∀ o, ∀ S ∈ M' o, ∀ u ∈ S, LetBy K u) → ∀ N L : ℕ, 1 ≤ N → 1 ≤ L →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ M : Fin m → List (List (Own F)), (∀ o, ∀ S ∈ M o, ∀ u ∈ S, LeavesIt K u) ∧ ∀ o, Matches (M o) N (k * L) (M' o) N L

/-- every number in the matrix is a real number -/
def Real' (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ a b, (M a b).im = 0

/-- the outputs of every ring but `r` -/
def allBut (r : Fin n) : Finset (Rd n) := Finset.univ.filter fun o => o.1 ≠ r

/-- the state of one family with one member, that reads marked throughout -/
def marked₁ : List (List (Outs n)) := [[fun _ => true]]

/-- the run of the page that crosses ring `r`'s own line once -/
def ownLine (r : Fin n) : DataRun n := ⟨[.inl r.succ], fun x => by
  rw [APFSib.DrawnOccupant.refOf, APFSib.DrawnOccupant.refOf, outOf_crossed]
  show Function.update (outOf x.1) r.succ (on (outOf x.1 r.succ)) 0 = _
  rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]⟩

/-- what is asked of the page: nothing done, and ring `r`'s own line crossed once, merged -/
def asked (r : Fin n) : APFSib.Lines.Ev n := [[APFSib.DrawnOccupant.nothing, ownLine r]]

end APFBuilder.OnceARecordIsKept
