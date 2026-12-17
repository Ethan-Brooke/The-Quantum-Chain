/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_two_ordinary_drawings_give_opposite_pulse_and_turn_tests
title: Both responses remain possible among the same ordinary drawings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The two specific original continuation families. Their common start, fixed readings and symmetry are checked before testing their internal response.
statement: Both give the ordinary traces and the same half turn. One has the contact and one lacks it. The chosen sign tests and lack of charge separation are realized on the original room.
-/
import Theorems.Thm_APFSeeker_one_positive_pulse_requires_the_entire_low_response_to_a_sign_turn

set_option autoImplicit false

namespace Seeker.Source190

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

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)


theorem both :
    (ordinary e4Net ∧ HalfTurn e4Net eight ∧ some 7 ∈ e4Net 0) ∧
    (ordinary Wide184.wide ∧ HalfTurn Wide184.wide eight ∧ some 7 ∉ Wide184.wide 0) := by
  have flips : ∀ c i, eight (c+2) (opposite i) = eight c i := by decide +kernel
  refine ⟨⟨?_,⟨opposite,?_,flips⟩,by decide⟩,⟨?_,⟨opposite,?_,flips⟩,by decide⟩⟩
  · intro c
    refine ⟨?_,fun _ => rfl⟩
    fin_cases c <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro c
    refine ⟨?_,fun t => Sign189.normal c (t.val+1)⟩
    fin_cases c <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

theorem alternative (u : List (Fin 3)) :
    predict Wide184.wide u = Sign189.travel (eight 0) u := by
  have cmd : command Wide184.wide = (fun c x => Sign189.alt c x) := by
    funext c x
    fin_cases c <;> rfl
  unfold predict
  rw [cmd]
  rfl

theorem unlike (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) (u : List (Fin 3))
    (test : u = [1,0,0] ∨ u = returnTest) :
    let s := reached 0 n.val home
    Complete C hr b (Origin188.probeAt n u []) (Origin188.result s u) ∧
    Complete C hr b (Sign189.leg n u) (Sign189.finish s u) ∧
    charge (Sign189.offer n u []) = keys ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,Sign189.offer n u []⟩ ∧
    cls C (Origin188.result s u) ≠ cls C (Sign189.finish s u) := by
  obtain ⟨_,_,_,_,_,_,_,ok,left⟩ := Origin188.trial C hc hr b n hp u []
  obtain ⟨got,_,_,_,_,bill,no,_,right⟩ := Sign189.trial C hc hr b n hp u []
  have arms : answer u [] = true ∧ Sign189.reply u [] ≠ true := by
    rcases test with rfl|rfl <;> decide +kernel
  refine ⟨ok arms.1,got,bill,fun e => arms.2 (no.mp e),?_⟩
  intro eq
  have same := Profile186.toSpent C _ _ eq
  exact arms.2 (right.mp ((iff_of_eq (congrFun same _)).mp (left.mpr arms.1)))

end Seeker.Source190
