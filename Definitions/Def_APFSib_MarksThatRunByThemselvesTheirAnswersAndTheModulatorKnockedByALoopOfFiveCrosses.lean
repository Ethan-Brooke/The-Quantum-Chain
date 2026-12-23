/-
name: APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
title: Marks that run by themselves, their answers, and the modulator knocked by a loop of five crosses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 comings: how many of the first N places are o. Marks: finitely many marks, what each reads, how they start, and an answer read off them. next, drawnAt, comes: a step, the marks
 and the answer after t steps. theModulator, round20: the loop with the modulator, and its twenty drawings. alikeOn: how many outputs of a ring read alike.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_LawsOfForm_Modulator
import Definitions.Def_APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought
import Theorems.Thm_APFSib_from_an_answer_to_which_no_run_leads_has_nought_with_the_other_conditions_an_answer_of_share_nought_has_nought

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

section sequences

variable {α : Type*} [DecidableEq α]

/-- How many of the first `N` are `o`. -/
def comings (x : ℕ → α) (o : α) (N : ℕ) : ℕ := ((Finset.range N).filter fun t => x t = o).card

end sequences

/-- Finitely many marks. `reads i` are the marks that mark `i` is drawn over. `answer` is read off which marks are drawn. -/
structure Marks (k : ℕ) where
  ι : Type
  fin : Fintype ι
  dec : DecidableEq ι
  reads : ι → List ι
  start : ι → Bool
  answer : (ι → Bool) → Fin k

namespace Marks

variable {k : ℕ} (m : Marks k)

/-- One step: each mark is drawn exactly when nothing it reads is drawn. -/
def next (s : m.ι → Bool) : m.ι → Bool := fun i => !(m.reads i).any s

/-- The marks after `t` steps. -/
def drawnAt (t : ℕ) : m.ι → Bool := m.next^[t] m.start

/-- The answer at step `t`. At every step there is one, and only one. -/
def comes (t : ℕ) : Fin k := m.answer (m.drawnAt t)

end Marks

/-- Spencer-Brown's modulator with eight marks, driven by its own feedback: marks 8 to 12 are a loop of five crosses, and mark 8 is the
knock. The answer read off is whether output 2 is drawn. -/
def theModulator : Marks 2 where
  ι := Fin 13
  fin := inferInstance
  dec := inferInstance
  reads := ![[8, 7], [0, 2], [0, 3], [2, 4], [8, 6], [4, 3], [1, 7], [6, 5], [12], [8], [9], [10], [11]]
  start := ![false, true, false, true, false, false, false, true, true, false, true, false, true]
  answer s := if s 2 then 1 else 0

/-- The modulator's round, step by step. -/
def round20 : Fin 20 → Fin 13 → Bool := ![
  ![false, true, false, true, false, false, false, true, true, false, true, false, true],
  ![false, true, false, true, false, false, false, true, false, false, true, false, true],
  ![false, true, false, true, true, false, false, true, false, true, true, false, true],
  ![false, true, false, false, true, false, false, true, false, true, false, false, true],
  ![false, true, true, false, true, false, false, true, false, true, false, true, true],
  ![false, false, true, false, true, false, false, true, false, true, false, true, false],
  ![false, false, true, false, true, false, false, true, true, true, false, true, false],
  ![false, false, true, false, false, false, false, true, true, false, false, true, false],
  ![false, false, true, false, false, true, false, true, true, false, true, true, false],
  ![false, false, true, false, false, true, false, false, true, false, true, false, false],
  ![false, false, true, false, false, true, true, false, true, false, true, false, true],
  ![false, false, true, false, false, true, true, false, false, false, true, false, true],
  ![true, false, true, false, false, true, true, false, false, true, true, false, true],
  ![true, false, false, false, false, true, true, false, false, true, false, false, true],
  ![true, false, false, true, false, true, true, false, false, true, false, true, true],
  ![true, false, false, true, false, false, true, false, false, true, false, true, false],
  ![true, false, false, true, false, false, true, false, true, true, false, true, false],
  ![false, false, false, true, false, false, true, false, true, false, false, true, false],
  ![false, true, false, true, false, false, true, false, true, false, true, true, false],
  ![false, true, false, true, false, false, false, false, true, false, true, false, false]]

/-- How many of the two outputs of ring `r` read alike. -/
def alikeOn {n : ℕ} (e p : Outs n) (r : Fin n) : ℕ := (Finset.univ.filter fun b : Bool => e (r, b) = p (r, b)).card

end APFSib.ClosingOnTheOccupant
