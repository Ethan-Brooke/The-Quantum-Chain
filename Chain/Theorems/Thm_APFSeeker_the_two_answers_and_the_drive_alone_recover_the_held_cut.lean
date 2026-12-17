/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_two_answers_and_the_drive_alone_recover_the_held_cut
title: The two real tests are followed by a return driven by the input alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Execution of the three original commands and the B01 equality theorem of 188.
statement: The two native readings and the input-only recovery return to the same phase, B01 class and available continuations with spent keys. The total resource includes every earlier step.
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


open Seeker.Origin188 (probeAt result commands inspect)

theorem restart (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (x y u : List (Fin 3))
    (hs : context89 s.2 0 = (false,eight 0))
    (lit : ∀ i, value (s.2.1 i) = true)
    (reset : run (run (run (eight 0) x) y) u = eight 0)
    (paid : Complete C hr b w (result (result s x) y)) :
    let r := result (result (result s x) y) u
    Complete C hr b (w.append (commands u)) r ∧
    (∀ i, value (r.2.1 i) = true) ∧ atPhase 0 r 0 ∧
    cls C r = cls C s ∧ residual C r = residual C s := by
  let t := result (result s x) y
  obtain ⟨_,_,_,m,_,f⟩ := Origin188.along x s _ hs
  obtain ⟨_,_,_,m',_,g⟩ := Origin188.along y _ _ f
  have now : ∀ i, value (t.2.1 i) = true :=
    fun i => (congrArg value (congrFun (m'.trans m) i)).trans (lit i)
  obtain ⟨done,last,reading,_,_,_⟩ := Origin188.extend C hr b w t _ u paid now g
  rw [reset] at reading
  have same : run (eight 0) (x ++ y ++ u) = run (eight 0) [] := by
    simpa only [run,List.foldl_append,List.foldl_nil] using reset
  have cat : result s (x ++ y ++ u) = result t u := by
    simp only [t,result,List.foldl_append]
  have eq : cls C (result t u) = cls C s := (congrArg (cls C) cat.symm).trans
    (Origin188.sameClass C s hs (x ++ y ++ u) [] same)
  exact ⟨done,last,reading,eq,Profile186.toSpent C _ _ eq⟩

theorem paidPair (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    let s := reached 0 n.val home
    let y := result s returnTest
    let r := restored s
    Complete C hr b (probeAt n returnTest []) y ∧
    cls C y = cls C s ∧ Complete C hr b (sequenceAt n) (pulseEnd s) ∧
    Complete C hr b (resetAt n) r ∧
    (∀ i, value (r.2.1 i) = true) ∧ atPhase 0 r 0 ∧
    cls C r = cls C s ∧ residual C r = residual C s := by
  obtain ⟨first,_,eq,_,_,second,_⟩ :=
    serial C hc hr b returnTest [1,0,0] back.1 back.2.1 back.2.2 n hp
  refine ⟨first,eq,second,?_⟩
  exact restart C hr b (sequenceAt n) _ returnTest [1,0,0] recovery hp
    (drawn 0 n.val) (by decide +kernel) second

end Seeker.Source190
