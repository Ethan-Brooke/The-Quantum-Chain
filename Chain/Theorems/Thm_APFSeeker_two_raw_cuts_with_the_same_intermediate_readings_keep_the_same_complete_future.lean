/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_two_raw_cuts_with_the_same_intermediate_readings_keep_the_same_complete_future
title: Every fixed drive preserves the full original task, and equal stage data suffice for the whole paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Every fixed drive preserves the full original task, and equal stage data suffice for the whole paid future. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOriginalCutAtAnArbitraryIntermediateStageOfOneRing

set_option autoImplicit false

namespace Seeker.Response284

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {r : Stage}


theorem start {q : Fin 4} (h : served C hr b w s (q,1)) :
    cut C hr b w s (held q) := h

theorem continueCut (h : cut C hr b w s r) (v : List Bool) :
    cut C hr b (w.append (program v)) (finish v s) (play v r) := by
  obtain ⟨e,f,g,t,j,k⟩ := many v s (h.2.1 0)
  have cheap : charge (program v) ⊆ keys := by rw [f]; exact Finset.empty_subset _
  have lit : ∀ i, value ((finish v s).2.1 i) = true := by rw [t]; exact h.2.1
  have task := Series150.keepsTask C hr s (finish v s) g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 e cheap task,lit,
    k.trans (congrArg (play v) h.2.2.1),j.trans h.2.2.2⟩

theorem identical {z : LocalWord} {t : Room} (h : cut C hr b w s r)
    (k : cut C hr b z t r) (eq : s.1 = t.1) : joined C hr b w z s t := by
  apply sameFuture C hr b w z s t h.1 k.1
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨eq,fun i => (h.2.1 i).trans (k.2.1 i).symm,Profile186.cells s t ?_⟩
  intro i
  fin_cases i
  · exact h.2.2.1.trans k.2.2.1.symm
  · exact h.2.2.2.trans k.2.2.2.symm

theorem readCut (h : cut C hr b w s r) (j : Fin 8) :
    let u := w.append (readCell (.inr (Timed150.j 0 j)))
    (InClass C gTwo (launch b) ⟨gTwo,u⟩ ↔ r.2 j = true) ∧
    (r.2 j = true → Complete C hr b u s) ∧ charge u = keys := by
  have e : Cells151.bit s (.inr (Timed150.j 0 j)) = r.2 j :=
    (Timed150.rawGate 0 j s).trans (congrFun (congrArg Prod.snd h.2.2.1) j)
  have a := Cells151.completeRead C hr b w s h.1 (.inr (Timed150.j 0 j))
  rw [e] at a
  exact a

end Seeker.Response284
