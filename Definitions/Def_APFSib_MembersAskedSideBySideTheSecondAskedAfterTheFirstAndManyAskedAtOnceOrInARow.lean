/-
name: APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
title: Members asked side by side, the second asked after the first, and many asked at once or in a row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the scatter: trials in a row, with every record kept, are one trial, Closet 5110ffd8e, 22 December 2026, on the author's word to him of 18:29, "Good proceed.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Full.sideBySide: two askings on two members as one asking. Full.onTheSecond: the second member asked once the first has answered. Full.ofMany, Full.inARow: N members asked the
 same, all at once, and one after another, with every record kept.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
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

/-- Two trials side by side, both records kept, are one trial. Its answer is the two answers. -/
def Full.sideBySide (M : Full eps (T n) k) (R : Full eps (T m) j) : Full eps (T (n * m)) (k * j) where
  L := M.L * R.L
  S z := branchOfBoth (M.S (finProdFinEquiv.symm z).1) (R.S (finProdFinEquiv.symm z).2)
  hL := Nat.mul_pos M.hL R.hL
  all := by
    rw [all_iff eps heps (T (n * m)) (hT _) _ (Nat.mul_pos M.hL R.hL)]
    have a := (all_iff eps heps (T n) (hT n) M.L M.hL M.S).1 M.all
    have b := (all_iff eps heps (T m) (hT m) R.L R.hL R.S).1 R.all
    simp only [does_both, both_adj, both_mul]
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin k × Fin j => both ((does M.L (M.S p.1))ᴴ * does M.L (M.S p.1)) ((does R.L (R.S p.2))ᴴ * does R.L (R.S p.2)),
      Fintype.sum_prod_type]
    simp only [both, ← Finset.mul_sum, ← map_sum, b, map_one, mul_one, a]

/-- The second member asked, once the first has answered. -/
def Full.onTheSecond (n k : ℕ) (R : Full eps (T m) j) : Later eps (T (n * m)) k j where
  L := 1 * R.L
  S _ x := branchOfBoth [[]] (R.S x)
  hL := Nat.mul_pos one_pos R.hL
  all _ := by
    rw [all_iff eps heps (T (n * m)) (hT _) _ (Nat.mul_pos one_pos R.hL)]
    have b := (all_iff eps heps (T m) (hT m) R.L R.hL R.S).1 R.all
    simp only [does_both, both_adj, both_mul]
    have e : does 1 ([[]] : Branch n) = 1 := by simp [does, runNum, ract]
    simp only [e, conjTranspose_one, mul_one, both, ← Finset.mul_sum, ← map_sum, b, map_one]

/-- Each of them asked the same, every record kept. -/
def Full.ofMany (M : Full eps (T n) k) : (N : ℕ) → Full eps (T (rings n N)) (rings k N)
  | 0 => askNothing eps heps T hT
  | N + 1 => M.sideBySide eps heps T hT (Full.ofMany M N)

/-- They are asked one after another: the first, its record kept, and then the rest in the same way. -/
def Full.inARow (M : Full eps (T n) k) : (N : ℕ) → Full eps (T (rings n N)) (rings k N)
  | 0 => askNothing eps heps T hT
  | N + 1 => (M.alongside eps heps T hT (rings n N)).andThen eps heps (T (n * rings n N)) (hT _) ((Full.inARow M N).onTheSecond eps heps T hT n k)

end APFSib.ClosingOnTheOccupant
