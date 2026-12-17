/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_moving_a_single_high_drive_changes_the_test_at_the_same_charge
title: One postponed pulse changes the physical result even at equal charge
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original mark tick and feedback words of pass 188. Compare the two words at the same initial phase.
statement: Swapping one high with one low preserves both command counts and the full union. The positive sign read ceases to be available and the original profiles differ.
-/
import Definitions.Def_APFSeeker_TheTwoPositiveReadsTheReturnAndTheSignAdvance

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


open Seeker.Origin188 (probeAt prefixAt result)

theorem ordered :
    returnTest.Perm exchange ∧ returnTest.length = 13 ∧
    returnTest.count 1 = 5 ∧ run (eight 0) exchange = (fun _ => false) := by
  refine ⟨?_,by decide,by decide,by decide +kernel⟩
  have move : List.Perm ([1,0,0,0,0,0] : List (Fin 3)) [0,1,0,0,0,0] :=
    List.Perm.swap _ _ _
  exact move.append_left [1,1,1,0,1,0,0]

theorem comparison (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (u v : List (Fin 3)) (pos : answer u [] = true) (fail : answer v [] ≠ true)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    let s := reached 0 n.val home
    Complete C hr b (probeAt n u []) (result s u) ∧
    Complete C hr b (prefixAt n v) (result s v) ∧
    charge (probeAt n v []) = keys ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,probeAt n v []⟩ ∧
    cls C (result s u) ≠ cls C (result s v) := by
  obtain ⟨_,_,_,_,_,_,_,done,r⟩ := Origin188.trial C hc hr b n hp u []
  obtain ⟨exec,_,_,_,_,pay,no,_,t⟩ := Origin188.trial C hc hr b n hp v []
  refine ⟨done pos,exec,pay,fun h => fail (no.mp h),?_⟩
  intro eq
  have identical := Profile186.toSpent C _ _ eq
  exact fail (t.mp ((iff_of_eq (congrFun identical _)).mp (r.mpr pos)))

theorem orderAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    let s := reached 0 n.val home
    Complete C hr b (probeAt n returnTest []) (result s returnTest) ∧
    Complete C hr b (prefixAt n exchange) (result s exchange) ∧
    charge (probeAt n exchange []) = keys ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,probeAt n exchange []⟩ ∧
    cls C (result s returnTest) ≠ cls C (result s exchange) := by
  exact comparison C hc hr b returnTest exchange back.2.1 (by decide +kernel) n hp

end Seeker.Source190
