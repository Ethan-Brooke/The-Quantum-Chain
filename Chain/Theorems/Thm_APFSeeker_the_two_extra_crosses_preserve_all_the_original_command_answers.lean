/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_two_extra_crosses_preserve_all_the_original_command_answers
title: All finite control sequences keep the same eight answers on the larger drawing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Two crosses whose lit states entail a lit older source.
statement: After every tick the extra signals imply old signals. On the invariant sector the projection to eight commutes with all three commands, including arbitrary interruptions.
-/
import Definitions.Def_APFSeeker_TheTwoExtraCrossesOnTheServedSignExperiment

set_option autoImplicit false

namespace Seeker.Origin188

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
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



open APFSib.EightMarks (cross valueOf)

theorem tickSafe (a : Bool) (x : Ten) : safe (APFSib.EightMarks.step wider a x) := by
  unfold safe
  simp [APFSib.EightMarks.step,cross,wider,valueOf]
  grind

theorem tickView (a : Bool) (x : Ten) (hx : safe x) :
    view (APFSib.EightMarks.step wider a x) = eightStep a (view x) := by
  have e : x 1 = false → x 8 = false := fun h => Bool.eq_false_iff.mpr
    (fun t => Bool.noConfusion ((hx.1 t).symm.trans h))
  have f : x 5 = false → x 9 = false := fun h => Bool.eq_false_iff.mpr
    (fun t => Bool.noConfusion ((hx.2 t).symm.trans h))
  funext i
  fin_cases i <;> simp [view,APFSib.EightMarks.step,cross,wider,valueOf,eightStep,nor2]
  all_goals grind

theorem extraView (c : Fin 3) (x : Ten) (hx : safe x) :
    safe (extra c x) ∧ view (extra c x) = op c (view x) := by
  fin_cases c
  · exact ⟨tickSafe false x,tickView false x hx⟩
  · exact ⟨tickSafe true x,tickView true x hx⟩
  · refine ⟨hx,?_⟩
    funext i
    fin_cases i <;> rfl

theorem traceView (u : List (Fin 3)) (x : Ten) (hx : safe x) :
    safe (trace x u) ∧ view (trace x u) = run (view x) u := by
  induction u generalizing x with
  | nil => exact ⟨hx,rfl⟩
  | cons c cs ih =>
    obtain ⟨ok,eq⟩ := extraView c x hx
    have rest := ih _ ok
    exact ⟨rest.1,rest.2.trans (congrArg (fun y => run y cs) eq)⟩

theorem sameAnswer (u v : List (Fin 3)) :
    trace (trace (embed (eight 0)) u) v 3 = answer u v := by
  have start : safe (embed (eight 0)) := by
    exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
  obtain ⟨ok,e⟩ := traceView u _ start
  have eq := (traceView v _ ok).2
  rw [e,show view (embed (eight 0)) = eight 0 from by funext i; fin_cases i <;> rfl] at eq
  exact congrFun eq 3

end Seeker.Origin188
