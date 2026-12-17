/-
APF Foundation Ledger — private research, Seeker 193
name: APFSeeker_one_input_schedule_reflects_the_held_cycle_and_another_drawing_can_reflect_it_differently
title: The fixed schedule selects E4 while the existence of a reflection does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 and 192 on the original served ring. Sib 490 motivated the question. No grid walk or space transformation is identified with this operation.
statement: Among the calibrated drawings the one ten-update pattern reflects precisely E4. A strict extension reflects using a different relative pattern.
-/
import Definitions.Def_APFSeeker_TheServedRingReflectedThroughOneFixedInputSchedule

set_option autoImplicit false

namespace Seeker.Reflection193

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Time185 APFOne.TurnWriter
open APFSib.EightMarks (Net HalfTurn e4Net)
open Seeker.Source190 (ordinary drawing possible)
open Seeker.Withdraw191 (joined cutPaid otherCut sameFuture)
open Seeker.Revive192

theorem exactFlip (w : Net 8) (h : ordinary w) (symm : HalfTurn w eight) :
    reflects w flipLevels ↔ w = e4Net := by
  obtain ⟨ha,hb,hd,eq⟩ := Source190.covered w h symm
  rw [eq]
  generalize w 0 = a at ha ⊢
  generalize w 1 = b at hb ⊢
  generalize w 6 = d at hd ⊢
  simp [possible] at ha hb hd
  unfold reflects
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

theorem otherFlip :
    ordinary alternative ∧ HalfTurn alternative eight ∧ alternative ≠ e4Net ∧
    (∀ i, e4Net i ⊆ alternative i) ∧
    reflects alternative [true,false,false,true,false,false,false,false,true,true,true,true] := by
  refine ⟨?_,⟨Source190.opposite,?_,?_⟩,?_,?_,?_⟩
  · intro c
    refine ⟨?_,fun t => ?_⟩
    · fin_cases c <;> decide +kernel
    · fin_cases c <;> fin_cases t <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · intro eq
    have bad : alternative 6 ≠ e4Net 6 := by decide +kernel
    exact bad (congrFun eq 6)
  · decide +kernel
  · intro p
    fin_cases p <;> decide +kernel

theorem flipPhase (s : Room) (p : Fin 4) (hp : atPhase 0 s p) :
    atPhase 0 (flipRoom s) (1-p) := by
  obtain ⟨h,hs,_⟩ := Source190.both.1
  obtain ⟨eq,d⟩ := (exactFlip e4Net h hs).mpr rfl p
  have base : context89 s.2 0 = (xor (input p) false,eight p) := by
    rw [show xor (input p) false = input p by cases input p <;> rfl]
    exact hp
  have e := method s (input p) false (eight p) flipLevels base
  unfold scheduleResult at e
  rw [eq,d] at e
  exact e

end Seeker.Reflection193
