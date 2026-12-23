/-
name: APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays
title: Marks that go through a trial's account, many members prepared alike, and the string that an answer says
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the scatter: trials in a row, with every record kept, are one trial, Closet 5110ffd8e, 22 December 2026, on the author's word to him of 18:29, "Good proceed.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 ByItsAccount: the marks of a trial's own list, in some order, with something or nothing owed at the start. many: N members prepared alike, one beside the other.
 askNothing: an asking with one answer, by the run that does nothing. said: the string of answers that an answer of the whole says.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount
import Theorems.Thm_APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j n m : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- These marks go through the trial's own account, in some order, with something or nothing owed at the start. -/
def ByItsAccount (P : Prep n) (M : Full eps (T n) k) (μ : Marks k) : Prop :=
  ∃ (A : List (Fin k × Bool)) (hA : 0 < A.length) (d₀ : Fin k → ℕ), A.Perm (accountOf (T n) M.S P.1) ∧ μ = marksOf A hA d₀

/-- As many members as asked, all prepared alike. -/
def many (P : Prep n) : (N : ℕ) → Prep (rings n N)
  | 0 => ones 1 le_rfl
  | N + 1 => besideIt P (many P N)

/-- Nothing asked. There is one answer. -/
def askNothing : Full eps (T 1) 1 where
  L := 1
  S _ := [[]]
  hL := le_rfl
  all := by
    rw [all_iff eps heps (T 1) (hT 1) 1 le_rfl]
    have e : does 1 ([[]] : Branch 1) = 1 := by simp [does, runNum, ract]
    rw [Fin.sum_univ_one, e]; simp

/-- The string of answers that an answer of the whole says. -/
def said : (N : ℕ) → Fin (rings k N) → List (Fin k)
  | 0, _ => []
  | N + 1, z => (finProdFinEquiv.symm z).1 :: said N (finProdFinEquiv.symm z).2

end APFSib.ClosingOnTheOccupant
