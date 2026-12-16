/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_first_write_forgets_the_neighboring_pair_on_the_same_three_address_service
title: The first write joins the two histories after the native neighbors have canceled in both rows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: The first write joins the two histories after the native neighbors have canceled in both rows. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_fifth_tick_keeps_the_number_while_the_two_members_exchange
import Theorems.Thm_APFSeeker_the_original_service_runs_through_both_neighboring_cuts_before_its_first_record
import Theorems.Thm_APFSeeker_the_two_rows_together_distinguish_the_lost_members_even_after_a_common_turn

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

open Seeker.TickOrbit101 (tick)
open APFPaper6.TwoWaysGrid (gainPair)

theorem missingBooks (b : Bool) (p : V3) :
    ¬ runs (.grid APFMark.Inside.twoModulators (.rdPair (0,1) p false)) (four b) ∧
    ¬ runs (.grid APFMark.Inside.twoModulators (.rdPair (0,2) p false)) (five b) ∧
    ¬ runs (.grid APFMark.Inside.twoModulators (.rdPair (0,0) p false)) (six b) ∧
    runs (.grid APFMark.Inside.twoModulators (.rdPair (0,0) p false)) (occTwo p) := by
  refine ⟨Bool.false_ne_true,Bool.false_ne_true,Bool.false_ne_true,?_⟩
  change decide (TiedGrid.pairRec (0,0) p false = TiedGrid.pairRec (0,0) p false) = true
  exact decide_eq_true rfl

theorem selected :
    gainPair false ((six false).1.2 site site) = gainPair false ((six true).1.2 site site) ∧
    gainPair true ((six false).1.2 site site) ≠ gainPair true ((six true).1.2 site site) ∧
    gainPair false ((six false).1.2 site site) ≠ zeroJ := by
  decide +kernel

theorem erased (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let afterWrite := fun b => act (writer site) (six b)
    six false ≠ six true ∧
    afterWrite false = afterWrite true ∧
    ¬ ∃ d : Room → Joint2, ∀ b, ∃ j, belongs b j ∧
      ∃ f : Num4 → Num4, Function.Injective f ∧ d (afterWrite b) = (f j.1,f j.2) := by
  intro afterWrite
  have yes (b : Bool) : afterWrite b = flatWrite named83 := (original C hc hr b).2.2.1.2.symm
  have same := (yes false).trans (yes true).symm
  exact ⟨fun e => homeDifference (congrArg (fun s : Room => s.1.2 site site) e),
    same,cannotSelect afterWrite same⟩

theorem sameFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {g : Ctx} (u : Word Fr gTwo g) :
    (InClass C gTwo (launch false) ⟨g,Coupling.trial.append u⟩ ↔
      InClass C gTwo (launch true) ⟨g,Coupling.trial.append u⟩) := by
  have test (b : Bool) := (original C hc hr b).2.2.2.2.2.2.2.2 u
  exact (test false).trans (test true).symm

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    Executes step throughFour (launch b) (four b) ∧
    step early late (tick .second) (four b) (five b) ∧
    gather (four b).1.2 2 light ((five b).1.2 site light) ∧
    ((five b).1.2 site light).1 = ⟨0,-2,2,0⟩ ∧
    step late gTwo (tick .third) (five b) (six b) ∧
    gather (five b).1.2 0 dark ((six b).1.2 site dark) ∧
    (six b).1.2 site dark = zeroJ ∧
    six b = flatCut b named83 ∧
    step gTwo gTwo (writer site) (six b) (flatWrite named83) ∧
    Complete C hr b Coupling.trial (flatFinish named83) := by
  obtain ⟨a,e,j,t⟩ := original C hc hr b
  obtain ⟨_,u,v,_,z,_⟩ := wordCuts b
  exact ⟨a,u,v,atLight b,lightValue b,z,atDark b,(atZero b).1,e,j,t⟩

end Seeker.Neighbors199
