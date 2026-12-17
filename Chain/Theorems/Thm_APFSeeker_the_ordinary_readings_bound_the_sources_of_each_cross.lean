/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_ordinary_readings_bound_the_sources_of_each_cross
title: Lit readings exclude every source outside the displayed sets
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Each exclusion has a recorded ordinary sample on which the source and the mark are both high.
statement: All subsets of the eight marks plus the input are allowed initially. Exact tests on the remaining subsets give the displayed possibilities.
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


theorem bounded (r : Row) (i : Fin 8)
    (fit : ∀ z ∈ samples, matchesRow r i z.1 z.2) : r ⊆ hull i := by
  have excluded : ∀ (k : Fin 8) (s : Option (Fin 8)), s ∉ hull k →
      ∃ z ∈ samples, z.2.testBit k.val = true ∧
        z.1.testBit (match s with | none => 8 | some j => j.val) = true := by
    intro k
    fin_cases k <;> decide +kernel
  intro s hs
  by_contra outside
  obtain ⟨z,hz,onMark,onSource⟩ := excluded i s outside
  have read := fit z hz
  unfold matchesRow at read
  have low := of_decide_eq_true (read.trans onMark) s hs
  exact Bool.noConfusion (low.symm.trans onSource)

theorem remaining (r : Row) (i : Fin 8)
    (fit : ∀ z ∈ samples, matchesRow r i z.1 z.2) : r ∈ possible i := by
  have table : ∀ k : Fin 8, ∀ o ∈ (hull k).powerset,
      (∀ z ∈ samples, matchesRow o k z.1 z.2) → o ∈ possible k := by
    intro k
    unfold matchesRow
    fin_cases k <;> decide +kernel
  exact table i r (Finset.mem_powerset.mpr (bounded r i fit)) fit

end Seeker.Source190
