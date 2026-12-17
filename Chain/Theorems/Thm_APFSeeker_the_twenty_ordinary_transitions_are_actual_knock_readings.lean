/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_twenty_ordinary_transitions_are_actual_knock_readings
title: An ordinary knock gives each of the tabulated transitions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Uninterrupted runs for four steps from each held vector and the four fixed-state tests.
statement: For any drawing matching the ordinary observations, every row gives the specified answers on the ordinary samples.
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


theorem toMask (w : Net 8) (i : Fin 8) (x y : ℕ)
    (go : APFSib.EightMarks.step w (x.testBit 8)
      (fun j => x.testBit j.val) = fun j => y.testBit j.val) :
    matchesRow (w i) i x y := by
  have e := congrFun go i
  change decide (∀ s ∈ w i,
    valueOf (x.testBit 8) (fun j => x.testBit j.val) s = false) = y.testBit i.val at e
  have f : valueOf (x.testBit 8) (fun j : Fin 8 => x.testBit j.val) =
      (fun s => x.testBit (match s with | none => 8 | some k => k.val)) := by
    funext s
    cases s <;> rfl
  rw [f] at e
  exact e

theorem observations (w : Net 8) (h : ordinary w) (i : Fin 8) :
    ∀ z ∈ samples, matchesRow (w i) i z.1 z.2 := by
  have advance (c : Fin 4) (t : Fin 4) :
      APFSib.EightMarks.step w (inputAt (c+1))
        (APFSib.EightMarks.run e4Net (inputAt (c+1)) (eight c) t.val) =
        APFSib.EightMarks.run e4Net (inputAt (c+1)) (eight c) (t.val+1) := by
    have eq : APFSib.EightMarks.run w (inputAt (c+1)) (eight c) t.val =
        APFSib.EightMarks.run e4Net (inputAt (c+1)) (eight c) t.val := by
      fin_cases t
      · rfl
      · exact (h c).2 0
      · exact (h c).2 1
      · exact (h c).2 2
    rw [← eq,← Wide184.runSucc]
    exact (h c).2 t
  have seen (a : Bool) (z y : Gates) (x v : ℕ)
      (go : APFSib.EightMarks.step w a z = y)
      (data : a = x.testBit 8 ∧ z = (fun j => x.testBit j.val) ∧
        y = (fun j => v.testBit j.val)) : matchesRow (w i) i x v := by
    rw [data.1,data.2.1,data.2.2] at go
    exact toMask _ _ _ _ go
  simp only [samples,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  constructor
  · exact seen _ _ _ _ _ (h 0).1 (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 0 0) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 0 1) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 0 2) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 0 3) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (h 1).1 (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 1 0) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 1 1) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 1 2) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 1 3) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (h 2).1 (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 2 0) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 2 1) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 2 2) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 2 3) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (h 3).1 (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 3 0) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 3 1) (by decide +kernel)
  constructor
  · exact seen _ _ _ _ _ (advance 3 2) (by decide +kernel)
  exact seen _ _ _ _ _ (advance 3 3) (by decide +kernel)

end Seeker.Source190
