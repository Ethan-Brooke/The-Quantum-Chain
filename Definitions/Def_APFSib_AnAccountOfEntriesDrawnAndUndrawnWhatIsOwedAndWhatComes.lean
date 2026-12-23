/-
name: APFSib_AnAccountOfEntriesDrawnAndUndrawnWhatIsOwedAndWhatComes
title: An account of entries drawn and undrawn, what is owed, and what comes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 worth, net: what an entry, and a whole list, comes to for an answer. entry: the entry at a step, going through over and over. owed, coming: what is owed to each answer at a step,
 and the answer that comes, if any. tally: the drawn less the undrawn so far.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks
import Theorems.Thm_APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

section going

variable {k : ℕ}

/-- What one entry adds to answer `o`: one if it is drawn, one off if it is not, and nothing if it is another answer's. -/
def worth (o : Fin k) (e : Fin k × Bool) : ℤ := if e.1 = o then (if e.2 then 1 else -1) else 0

/-- What the whole account comes to, for `o`: the drawn less the undrawn. -/
def net (A : List (Fin k × Bool)) (o : Fin k) : ℤ := (A.map (worth o)).sum

variable (A : List (Fin k × Bool)) (hA : 0 < A.length) (d₀ : Fin k → ℕ)

/-- The entry that is come to at step `t`, going through over and over. -/
def entry (t : ℕ) : Fin k × Bool := A[t % A.length]'(Nat.mod_lt _ hA)

/-- What is owed. An undrawn output leaves a debt to its answer, and a drawn one pays one off. -/
def owed : ℕ → Fin k → ℕ
  | 0 => d₀
  | t + 1 => Function.update (owed t) (entry A hA t).1 (if (entry A hA t).2 then owed t (entry A hA t).1 - 1 else owed t (entry A hA t).1 + 1)

/-- What comes at step `t`: an answer, when its output is drawn and nothing is owed to it; else nothing. -/
def coming (t : ℕ) : Option (Fin k) := if (entry A hA t).2 = true ∧ owed A hA d₀ t (entry A hA t).1 = 0 then some (entry A hA t).1 else none

/-- The tally so far. -/
def tally (o : Fin k) (t : ℕ) : ℤ := ∑ s ∈ Finset.range t, worth o (entry A hA s)

end going

end APFSib.ClosingOnTheOccupant
