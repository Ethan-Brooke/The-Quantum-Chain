/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_wider_route_uses_the_same_feedback_and_turn_on_the_original_word
title: The same three requests with a different native low and high update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: First-ring expression action and native feedback, with the original gate turn.
statement: Every finite request word executes on the existing room and keeps the full listed memory, other ring and grid at its cuts.
-/
import Theorems.Thm_APFSeeker_the_wider_update_runs_on_the_first_ring_in_the_original_room

set_option autoImplicit false

namespace Seeker.Sign189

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

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)


theorem perform (s : Room) (c : Fin 3) :
    Executes step (word c) s (out c s) ∧ charge (word c) ⊆ keys ∧
    (out c s).1 = s.1 ∧ (out c s).2.1 = s.2.1 ∧
    context89 (out c s).2 1 = context89 s.2 1 := by
  have right (t : Room) : context89 (act (feedback 0) t).2 1 = context89 t.2 1 :=
    congrArg APFMark.Inside.readsCell
      (the_first_feed_back_runs_the_first_part_and_leaves_the_second t.2).2
  fin_cases c
  · refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,rfl,listed s,second s⟩
    change keptFrag _ _ _ otherTick ∪ ∅ ⊆ _
    rw [otherKeys,Finset.empty_union]
    exact Finset.empty_subset _
  · refine ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,?_,rfl,?_,?_⟩
    · change keptFrag _ _ _ (feedback 0) ∪ (keptFrag _ _ _ otherTick ∪
        (keptFrag _ _ _ (feedback 0) ∪ ∅)) ⊆ _
      rw [otherKeys,Finset.empty_union,Finset.union_empty,Finset.union_idempotent]
      have m := Erase151.cheapBare 0 0
      change keptFrag _ _ _ (feedback 0) ∪ ∅ ⊆ keys at m
      rwa [Finset.union_empty] at m
    · funext i
      fin_cases i <;> rfl
    · exact (right (act otherTick (act (feedback 0) s))).trans
        ((second (act (feedback 0) s)).trans (right s))
  · exact Origin188.turnWord s

theorem action (s : Room) (c : Fin 3) (x : Gates) (start : context89 s.2 0 = (false,x)) :
    context89 (out c s).2 0 = (false,alt c x) := by
  fin_cases c
  · change context89 (act otherTick s).2 0 = _
    rw [first,start]
    rfl
  · change context89 (act (feedback 0) (act otherTick (act (feedback 0) s))).2 0 = _
    rw [Split150.feedbackReading,first,Split150.feedbackReading,start]
    rfl
  · change context89 (act turn s).2 0 = _
    rw [Origin188.turnFirst,start]
    rfl

theorem along (cs : List (Fin 3)) (s : Room) (x : Gates)
    (start : context89 s.2 0 = (false,x)) :
    let z := finish s cs
    Executes step (words cs) s z ∧ charge (words cs) ⊆ keys ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
    context89 z.2 0 = (false,travel x cs) := by
  induction cs generalizing s x with
  | nil => exact ⟨rfl,Finset.empty_subset _,rfl,rfl,rfl,start⟩
  | cons c cs ih =>
    obtain ⟨go,pay,grid,listed,other⟩ := perform s c
    obtain ⟨go',pay',grid',listed',other',final⟩ := ih _ _ (action s c x start)
    refine ⟨(executes_append step (word c) (words cs) _ _).mpr ⟨_,go,go'⟩,
      ?_,grid'.trans grid,listed'.trans listed,other'.trans other,final⟩
    rw [words,charge_append]
    exact Finset.union_subset pay pay'


end Seeker.Sign189
