/-
name: APFAuditor_TwoStatesPooledTheirMassesAndTheShareAsAnAnswer
title: Two states pooled, their masses, and the share as an answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 joined: the families of two states taken together. ans: a question's share on a state. mass: what a state holds in all.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them

set_option autoImplicit false

namespace APFAuditor.Mix292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

def joined (F G : Kept n) : Kept n :=
  ⟨F.1 ++ G.1, by
    obtain ⟨p,hp,hn⟩ := F.2
    exact ⟨p,List.mem_append.mpr (Or.inl hp),hn⟩⟩

noncomputable def ans (F : Kept n) (q : Question eps T) := share eps T q.N q.L q.E F.1

noncomputable def mass (F : Kept n) := (outerOf F.1).trace.re

end APFAuditor.Mix292
