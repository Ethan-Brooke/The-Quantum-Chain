/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_two_input_tests_and_their_positive_reads_run_in_series_on_the_original_three_keys
title: Two input questions run in series on the same served ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original 188 trial and the first-sign cell test in the actual receiver. No internal gate is set by the preparation beyond the ordinary common phase.
statement: The longer test returns to the same held readings and B01 class. Its positive read is followed by the short pulse and a second positive read at the original whole bill.
-/
import Definitions.Def_APFSeeker_TheOrdinaryTransitionsAndAnInputOnlyTestOfTheDisturbedSign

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


open Seeker.Origin188 (probeAt result commands inspect)

theorem back : run (eight 0) returnTest = eight 0 ∧
    answer returnTest [] = true ∧ answer [1,0,0] [] = true := by
  decide +kernel

theorem serial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (u v : List (Fin 3)) (r : run (eight 0) u = eight 0)
    (positive : answer u [] = true) (another : answer v [] = true)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    let s := reached 0 n.val home
    let y := result s u
    let z := result y v
    let w := probeAt n u []
    let p := w.append (commands v)
    Complete C hr b w y ∧ atPhase 0 y 0 ∧ cls C y = cls C s ∧
    residual C y = residual C s ∧ Complete C hr b p z ∧
    Complete C hr b (p.append inspect) z ∧
    cls C z = cls C (result s v) := by
  let s := reached 0 n.val home
  let y := result s u
  let z := result y v
  let w := probeAt n u []
  let p := w.append (commands v)
  have start : context89 s.2 0 = (false,eight 0) := hp
  obtain ⟨_,_,_,_,_,_,_,read,_⟩ := Origin188.trial C hc hr b n hp u []
  have ok : Complete C hr b w y := read positive
  obtain ⟨_,lit,hold,_,_,_⟩ := Origin188.extend C hr b _ s (eight 0) u
    (beforeTests C hc hr b 0 n.val) (drawn 0 n.val) start
  rw [r] at hold
  have eq : cls C y = cls C s := Origin188.sameClass C s start u [] r
  obtain ⟨front,_,last,_,_,_⟩ := Origin188.extend C hr b w y (eight 0) v ok lit hold
  obtain ⟨_,test,_⟩ := Cells151.completeRead C hr b p z front (.inr (j 0 3))
  have bit : Cells151.bit z (.inr (j 0 3)) = true :=
    (Timed150.rawGate 0 3 z).trans ((congrFun (congrArg Prod.snd last) 3).trans another)
  refine ⟨ok,hold,eq,Profile186.toSpent C _ _ eq,front,test bit,?_⟩
  have coincide : run (eight 0) (u ++ v) = run (eight 0) v := by
    have cat : run (eight 0) (u ++ v) = run (run (eight 0) u) v := by
      simp only [run,List.foldl_append]
    rw [cat,r]
  have cat : result s (u ++ v) = result y v := by simp only [y,result,List.foldl_append]
  exact (congrArg (cls C) cat.symm).trans (Origin188.sameClass C s start (u ++ v) v coincide)

end Seeker.Source190
