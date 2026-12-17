/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_each_interrupted_update_has_its_original_cost_and_keeps_the_other_ring
title: Each interrupted update is a native operation with the other ring fixed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The scan and cut laws of pass 150 and the zero-key tick on the first ring.
statement: An optional input flip and one tick execute without additional addresses, keeping grid and listed marks and the other ring. A calibrated scan succeeds exactly for the resulting vector.
-/
import Definitions.Def_APFSeeker_TheOneKnockUsingInterruptedInputsAndAllMarksChecked

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


open Seeker.Split150 (feedback)
open Seeker.Trace150 (scan gates)

theorem moves (q : Bool) (s : Room) :
    Executes step (move q) s (moved q s) ∧ charge (move q) ⊆ keys ∧
    (moved q s).1 = s.1 ∧ (moved q s).2.1 = s.2.1 ∧
    context89 (moved q s).2 1 = context89 s.2 1 := by
  cases q
  · have off : context89 (act (feedback 0) s).2 1 = context89 s.2 1 :=
      congrArg APFMark.Inside.readsCell
        (APFMark.Wired.the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).2
    exact ⟨Erase151.runBare 0 s 1,Erase151.cheapBare 0 1,Trace150.cutGrid 0 s 1,
      Trace150.cutListed 0 s 1,(Profile186.other (act (feedback 0) s) 0 1 (by decide)).trans off⟩
  · have cheap : charge (Word.single (tick 0)) ⊆ keys := by
      change keptFrag _ _ _ (tick 0) ∪ ∅ ⊆ _
      rw [Split150.keptTick,Finset.empty_union]
      exact Finset.empty_subset _
    have listed : (act (tick 0) s).2.1 = s.2.1 := by funext i; fin_cases i <;> rfl
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,cheap,rfl,listed,Profile186.other s 0 1 (by decide)⟩

theorem update (s : Room) (a v : Bool) (x : Gates) (atStart : context89 s.2 0 = (a,x)) :
    context89 (moved (a == v) s).2 0 = (v,eightStep v x) := by
  cases a <;> cases v <;> simp [moved,Trace150.cut,Split150.tickReading,
    Split150.feedbackReading,atStart]

theorem readAll (s : Room) (m : Gates) (h : s.2.1 0 = scratch) (z : Room) :
    Executes step (scan 0 m scratch gates) s z ↔ m = (context89 s.2 0).2 ∧ z = s := by
  rw [Trace150.scanIff 0 m scratch s h]
  constructor
  · rintro ⟨answers,rfl⟩
    exact ⟨funext (fun i => (answers i (by simp [gates])).symm.trans
      (Timed150.rawGate 0 i z)),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun i _ => Timed150.rawGate 0 i z,rfl⟩

theorem walkCost (w : Net 8) (a : Bool) (zs : List Ring) :
    charge (walk w a zs) ⊆ keys := by
  induction zs generalizing a with
  | nil => exact Finset.empty_subset _
  | cons z zs ih =>
    rw [walk,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset (moves _ home).2.1
      (Trace150.scanCost _ _ _ _)) (ih _)

end Seeker.Arity187
