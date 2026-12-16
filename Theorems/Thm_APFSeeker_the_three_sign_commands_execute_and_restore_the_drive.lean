/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_three_sign_commands_execute_and_restore_the_drive
title: The low and high commands and the signed turn stay inside the serving keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original split update, its feedback fragment and the native two-sign wire.
statement: At a low drive cut each command gives the requested pair action. The complete word executes and the input, opposite ring and listed cells return.
-/
import Theorems.Thm_APFSeeker_the_quarter_turn_on_the_two_signs_is_an_original_wire_and_keeps_no_new_key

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



open Seeker.Split150 (feedback feedbackReading)
open Seeker.Arity187 (moved move moves update)

theorem perform (s : Room) (c : Fin 3) :
    Executes step (command c) s (effect c s) ∧ charge (command c) ⊆ keys ∧
    (effect c s).1 = s.1 ∧ (effect c s).2.1 = s.2.1 ∧
    context89 (effect c s).2 1 = context89 s.2 1 := by
  fin_cases c
  · exact moves true s
  · obtain ⟨go,pay,grid,listed,other⟩ := moves false s
    have last := Erase151.runBare 0 (moved false s) 0
    have cheap := Erase151.cheapBare 0 0
    have right := APFMark.Wired.the_first_feed_back_runs_the_first_part_and_leaves_the_second
      (moved false s).2
    refine ⟨(executes_append step (move false) (.single (feedback 0)) _ _).mpr
      ⟨_,go,last⟩,?_,grid,?_,(congrArg APFMark.Inside.readsCell right.2).trans other⟩
    · change charge ((move false).append (.single (feedback 0))) ⊆ _
      rw [charge_append]
      exact Finset.union_subset pay cheap
    · exact (Trace150.cutListed 0 (moved false s) 0).trans listed
  · exact turnWord s

theorem action (s : Room) (c : Fin 3) (x : Gates) (start : context89 s.2 0 = (false,x)) :
    context89 (effect c s).2 0 = (false,op c x) := by
  fin_cases c
  · exact update s false false x start
  · change context89 (act (feedback 0) (moved (false == true) s)).2 0 = _
    rw [feedbackReading,update s false true x start]
    rfl
  · change context89 (act turn s).2 0 = _
    rw [turnFirst,start]
    rfl

theorem along (cs : List (Fin 3)) (s : Room) (x : Gates)
    (start : context89 s.2 0 = (false,x)) :
    let z := result s cs
    Executes step (commands cs) s z ∧ charge (commands cs) ⊆ keys ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
    context89 z.2 0 = (false,run x cs) := by
  induction cs generalizing s x with
  | nil => exact ⟨rfl,Finset.empty_subset _,rfl,rfl,rfl,start⟩
  | cons c cs ih =>
    obtain ⟨go,pay,grid,listed,other⟩ := perform s c
    obtain ⟨go',pay',grid',listed',other',final⟩ := ih _ _ (action s c x start)
    refine ⟨(executes_append step (command c) (commands cs) _ _).mpr ⟨_,go,go'⟩,
      ?_,grid'.trans grid,listed'.trans listed,other'.trans other,final⟩
    rw [commands,charge_append]
    exact Finset.union_subset pay pay'

end Seeker.Origin188
