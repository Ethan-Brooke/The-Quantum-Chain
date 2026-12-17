/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_a_continuous_checked_walk_runs_exactly_for_matching_predictions
title: A continuous interrogation succeeds exactly on matching predictions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The unmodified single step, the calibrated scans and the prescribed input sequence.
statement: All successful scans restore their exact cut. An aligned table is followed without loading any intermediate data. The endpoint carries the final held readings.
-/
import Theorems.Thm_APFSeeker_each_interrupted_update_has_its_original_cost_and_keeps_the_other_ring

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


open Seeker.Trace150 (scan gates)

/-- The calibrated reads are actual fragments. On success their composition
    is exactly the same room as the one reached without these reads. -/
theorem inspectStep (w : Net 8) (a : Bool) (z : Ring) (s t : Room)
    (init : context89 s.2 0 = (a,z.2)) (clean : s.2.1 0 = scratch) :
    Executes step ((move (a == z.1)).append
      (scan 0 (APFSib.EightMarks.step w z.1 z.2) scratch gates)) s t ↔
    APFSib.EightMarks.step w z.1 z.2 = eightStep z.1 z.2 ∧ t = moved (a == z.1) s := by
  have m := moves (a == z.1) s
  have heldOver := (congrFun m.2.2.2.1 0).trans clean
  have check := readAll _ (APFSib.EightMarks.step w z.1 z.2) heldOver t
  rw [update s a z.1 z.2 init] at check
  rw [executes_append]
  constructor
  · rintro ⟨y,go,read⟩
    have e := Trial150.sameEnd go m.1
    subst y
    exact check.mp read
  · intro ok
    exact ⟨_,m.1,check.mpr ok⟩

theorem walkIff (w : Net 8) (a : Bool) (x : Gates) (s t : Room) (zs : List Ring)
    (h : aligned x zs) (init : context89 s.2 0 = (a,x)) (clean : s.2.1 0 = scratch) :
    Executes step (walk w a zs) s t ↔ predicts w zs ∧ t = endpoint s a zs := by
  induction zs generalizing s a x with
  | nil =>
    change s = t ↔ predicts w [] ∧ t = s
    exact ⟨fun eq => ⟨by simp [predicts],eq.symm⟩,fun e => e.2.symm⟩
  | cons z zs ih =>
    obtain ⟨rfl,tail⟩ := h
    have hr := update s a z.1 z.2 init
    have cleanNext := (congrFun (moves (a == z.1) s).2.2.2.1 0).trans clean
    have rest := ih _ _ _ tail hr cleanNext
    have split : predicts w (z :: zs) ↔
        APFSib.EightMarks.step w z.1 z.2 = eightStep z.1 z.2 ∧ predicts w zs := by
      simp [predicts]
    rw [walk,executes_append,split,endpoint]
    constructor
    · rintro ⟨u,read,more⟩
      obtain ⟨good,rfl⟩ := (inspectStep w a z s u init clean).mp read
      obtain ⟨pass,hit⟩ := rest.mp more
      exact ⟨⟨good,pass⟩,hit⟩
    · rintro ⟨⟨read,more⟩,hit⟩
      exact ⟨_,(inspectStep w a z s _ init clean).mpr ⟨read,rfl⟩,rest.mpr ⟨more,hit⟩⟩

theorem finalReading (a : Bool) (x : Gates) (s : Room) (zs : List Ring)
    (h : aligned x zs) (init : context89 s.2 0 = (a,x))
    :
    let t := endpoint s a zs
    t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ context89 t.2 1 = context89 s.2 1 ∧
    context89 t.2 0 = (zs.foldl (fun _ z => z.1) a,eight 1) := by
  induction zs generalizing s a x with
  | nil =>
    exact ⟨rfl,rfl,rfl,init.trans (congrArg (fun z => (a,z)) (show x = eight 1 from h))⟩
  | cons z zs ih =>
    obtain ⟨rfl,tail⟩ := h
    obtain ⟨_,_,grid,listed,other⟩ := moves (a == z.1) s
    obtain ⟨g,l,o,last⟩ := ih _ _ _ tail (update s a z.1 z.2 init)
    exact ⟨g.trans grid,l.trans listed,o.trans other,last⟩

end Seeker.Arity187
