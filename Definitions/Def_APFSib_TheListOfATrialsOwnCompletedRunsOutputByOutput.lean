/-
name: APFSib_TheListOfATrialsOwnCompletedRunsOutputByOutput
title: The list of a trial's own completed runs, output by output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 readOff: what a list of ends gives to one answer, ring by ring, both listed outputs. accountOf: for each answer, all its completed runs, each with the test of one of its own ends.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AnAccountOfEntriesDrawnAndUndrawnWhatIsOwedAndWhatComes
import Theorems.Thm_APFSib_going_through_a_list_of_drawn_and_undrawn_entries_over_and_over_with_undrawn_ones_owed_each_answer_comes_in_the_share_of_its_drawn_less_undrawn

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

/-- What the ends of a list of completed runs give to one answer: ring by ring, both listed outputs, drawn or not. -/
def readOff (o : Fin k) (Z : List (Outs n)) : List (Fin k × Bool) :=
  Z.flatMap fun z => (List.finRange n).flatMap fun r => [(o, z (r, false)), (o, z (r, true))]

/-- **The account of a trial.** For each answer, all its completed runs: prepared at the seat, one of its merged runs, then the test of
one of its own ends. -/
def accountOf (T : Outs n → List (Hold n)) (S : Fin k → Branch n) (P : List (Outs n)) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun o => readOff o (endsOf T (endsAfter (S o) P) (S o) P)

variable (eps : ℝ) (heps : 0 < eps)

variable (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

end APFSib.ClosingOnTheOccupant
