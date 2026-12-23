/-
name: APFAuditor_TheConditionsOnTrialsRunByMarksWithoutTheOneOnLaterAskings
title: The conditions on trials run by marks, without the one on later askings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Other: the conditions of `RunByMarks` but for `stays`. changeLaw: one over the number of answers if every share is above nought, and the share otherwise.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks
import Theorems.Thm_APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had

set_option autoImplicit false

namespace APFAuditor.X294

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The other five requirements, including the type of run. -/
structure Other (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → ∀ o, (run k g P M).howOften o = (run k g P' M').howOften o
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k) o, (run k (g * m) (besideIt P Q) (M.alongside eps heps T hT m)).howOften o = (run k g P M).howOften o
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, (run k g P (M.named eps (T g) s)).howOften o = (run k g P M).howOften (s o)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → ∀ t, (run k g P M).comes t ≠ o

open scoped Classical

noncomputable def changeLaw (x : Fin k → ℝ) (o : Fin k) : ℝ :=
  if (∀ i, x i ≠ 0) then 1 / (k:ℝ) else x o

end APFAuditor.X294
