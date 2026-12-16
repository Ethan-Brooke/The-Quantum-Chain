/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_the_interrupted_trace_determines_every_source_without_an_arity_assumption
title: One trace determines every source of arbitrary crosses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The fifteen prescribed rows and the simultaneous cross of row 1527.
statement: Each possible connection is exposed. A drawing agrees at every row if and only if it is the original labelled E4 drawing. The starting data in later rows follow by the actual update.
-/
import Definitions.Def_APFSeeker_TheOneKnockUsingInterruptedInputsAndAllMarksChecked

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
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
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


/-- The starts in the table are the preceding outputs, including all interruptions.
    The very last update reaches the next ordinary held state. -/
theorem valid : aligned (eight 0) rows := by
  simp only [rows,aligned]
  decide +kernel

/-- For each putative source s at mark i, one observation has s active
    and all the actual sources other than s inactive. -/
theorem witnesses (i : Fin 8) (s : Src) :
    ∃ z ∈ rows, valueOf z.1 z.2 s = true ∧
      ∀ r ∈ e4Net i, r ≠ s → valueOf z.1 z.2 r = false := by
  fin_cases i <;> revert s <;> decide +kernel

theorem allRows (w : Net 8) : predicts w rows ↔ w = e4Net := by
  constructor
  · intro same
    have eq (z : Ring) (hz : z ∈ rows) (i : Fin 8) :
        (∀ r ∈ w i, valueOf z.1 z.2 r = false) ↔
        (∀ r ∈ e4Net i, valueOf z.1 z.2 r = false) := by
      have h := congrFun ((same z hz).trans (e4Net_step_is_eightStep _ _).symm) i
      unfold APFSib.EightMarks.step cross at h
      exact decide_eq_true_iff.symm.trans
        ((iff_of_eq (congrArg (fun b => b = true) h)).trans decide_eq_true_iff)
    have sub (i : Fin 8) : w i ⊆ e4Net i := by
      intro s mem
      obtain ⟨z,hz,onOne,off⟩ := witnesses i s
      by_contra absent
      have allOff := (eq z hz i).mpr (fun r hr => off r hr (fun e => absent (e ▸ hr)))
      exact Bool.noConfusion (onOne.symm.trans (allOff s mem))
    funext i
    apply Finset.Subset.antisymm (sub i)
    intro s mem
    obtain ⟨z,hz,onOne,off⟩ := witnesses i s
    by_contra absent
    have allOff := (eq z hz i).mp (fun r hr => off r (sub i hr) (fun e => absent (e ▸ hr)))
    exact Bool.noConfusion (onOne.symm.trans (allOff s mem))
  · rintro rfl z _
    exact e4Net_step_is_eightStep _ _

end Seeker.Arity187
