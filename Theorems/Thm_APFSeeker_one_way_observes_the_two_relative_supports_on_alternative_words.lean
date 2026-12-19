/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_one_way_observes_the_two_relative_supports_on_alternative_words
title: One way observes the two relative supports on alternative words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: One way observes the two relative supports on alternative words. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerRelativeSignWiresAndTwoQuestionsAtTheReceiver

set_option autoImplicit false

namespace Seeker.Reference292

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)

theorem numberOf {s : Room} {a : Pair} (h : paired s a) :
    asOne s = number a := by
  unfold asOne
  rw [readAt _ _ h]
  rfl

theorem twoOpen (rec : Rc → Bool) (k : Fin 3) (q : NumG) :
    APFTwoG.MarkWorld.InClass k (rec,q) (secondQ k) ↔ SideOpen false (relay (relay q)) := by
  rw [Read221.paid]
  change (∃ z, Executes APFTwoG.MarkWorld.step
    (.cons (.cross k) (question (k+1) false).2) (rec,q) z) ↔ _
  rw [Read221.tailRuns]
  change (True ∧ ∃ z, Executes APFTwoG.MarkWorld.step (question (k+1) false).2
    (rec,relay q) z) ↔ _
  rw [true_and,← Read221.paid]
  exact actualQuestion rec _ false _

theorem twoKey (k : Fin 3) :
    APFTwoG.MarkWorld.resource k (secondQ k) = {((k+1)+1,false)} := by
  change (∅ : Finset Rc) ∪ APFTwoG.MarkWorld.resource (k+1) (question (k+1) false) = _
  rw [oneKey,Finset.empty_union]

theorem supports (a : Pair) :
    (SideOpen true (relay (number a)) ↔ firstB a = true) ∧
    (SideOpen false (relay (relay (number a))) ↔ secondB a = true) := by
  rcases a with ⟨i,j⟩
  revert i j
  simp only [SideOpen]
  decide +kernel

theorem twoQuestions {s : Room} {a : Pair} (h : paired s a) (rec : Rc → Bool) (k : Fin 3) :
    (accepts rec k true (asOne s) ↔ firstB a = true) ∧
    (APFTwoG.MarkWorld.InClass k (rec,asOne s) (secondQ k) ↔ secondB a = true) := by
  rw [numberOf h,actualQuestion,twoOpen]
  exact supports a

end Seeker.Reference292
