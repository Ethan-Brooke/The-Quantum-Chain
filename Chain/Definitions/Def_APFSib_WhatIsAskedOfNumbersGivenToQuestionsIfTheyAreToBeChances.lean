/-
name: APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances
title: What is asked of numbers given to questions if they are to be chances
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Chances: the numbers are nought or more; those of questions asked together sum to one; questions that no state's bills tell apart have one number; a question that
 returns the whole on this state has the number one. A definition of what is asked, and no claim that anything has it. part: one of the questions asked together.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_MatricesWithRationalEntriesAndThoseThatAreAnEventsSummedSquaresUpToAScale
import Theorems.Thm_APFSib_every_finite_measurement_whose_entries_have_rational_parts_is_asked_exactly_by_the_fragment

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- One of the questions asked together. -/
noncomputable def part (M : Asked eps T) (o : Fin M.k) : Question eps T := (fragment eps heps T hT).effectOf M o

/-- **What is asked of chances,** for one state `F`. Each question has a number, nought or more. Questions asked together sum to
one. Questions that no state's bills tell apart have one number. A question that returns, on `F`, everything has the number one. -/
structure Chances (chance : Question eps T → ℝ) (F : Kept n) : Prop where
  nonneg : ∀ q, 0 ≤ chance q
  together : ∀ M : Asked eps T, ∑ o, chance (part eps heps T hT M o) = 1
  same : ∀ q q' : Question eps T, (∀ G : Kept n, share eps T q.N q.L q.E G.1 = share eps T q'.N q'.L q'.E G.1) → chance q = chance q'
  certain : ∀ q : Question eps T, share eps T q.N q.L q.E F.1 = 1 → chance q = 1

end APFSib.ClosingOnTheOccupant
