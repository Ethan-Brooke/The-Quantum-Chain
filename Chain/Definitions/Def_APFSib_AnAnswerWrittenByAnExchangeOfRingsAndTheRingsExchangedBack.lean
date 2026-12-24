/-
name: APFSib_AnAnswerWrittenByAnExchangeOfRingsAndTheRingsExchangedBack
title: An answer written by an exchange of rings, and the rings exchanged back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 Full.written: ask, and with each run of an answer exchange two rings of a second member. exchangeBack: exchange them back, whichever answer came.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide
import Theorems.Thm_APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- Ask, and write the answer: with each run of answer `o`, the rings of a second member are exchanged, the first ring with ring `o`. -/
def Full.written (M : Full eps (T n) k) (z : Fin k) : Full eps (T (n * k)) k where
  L := M.L * 1
  S o := branchOfBoth (M.S o) [[RMove.exch (Equiv.swap z o)]]
  hL := Nat.mul_pos M.hL one_pos
  all := by
    rw [all_iff eps heps (T (n * k)) (hT _) _ (Nat.mul_pos M.hL one_pos)]
    have h := (all_iff eps heps (T n) (hT n) M.L M.hL M.S).1 M.all
    simp only [does_both, exchange_does, both_adj, both_mul, exchange_turns]
    simp only [both, map_one, mul_one, ← map_sum, h]

/-- Whichever answer came, exchange the rings back. It is one exchange of rings, and it has one answer. -/
def exchangeBack (n : ℕ) (z : Fin k) : Later eps (T (n * k)) k 1 where
  L := 1 * 1
  S o _ := branchOfBoth [[]] [[RMove.exch (Equiv.swap z o)]]
  hL := le_rfl
  all o := by
    rw [all_iff eps heps (T (n * k)) (hT _) _ le_rfl]
    have e : does 1 ([[]] : Branch n) = 1 := by simp [does, runNum, ract]
    have f : does 1 (branchOfBoth ([[]] : Branch n) [[RMove.exch (Equiv.swap z o)]]) = both 1 (APFOccupant.RingWords.P (Equiv.swap z o)) := by
      have := does_both 1 1 ([[]] : Branch n) [[RMove.exch (Equiv.swap z o)]]
      rwa [e, exchange_does, one_mul] at this
    rw [Fin.sum_univ_one, f, both_adj, both_mul, exchange_turns, conjTranspose_one, mul_one, both_ones]

end APFSib.ClosingOnTheOccupant
