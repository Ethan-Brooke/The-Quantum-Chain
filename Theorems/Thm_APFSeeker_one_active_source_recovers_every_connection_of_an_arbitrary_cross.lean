/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_one_active_source_recovers_every_connection_of_an_arbitrary_cross
title: Single-source responses identify all incoming connections without an arity premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib row 1527 on arbitrary source sets, the original E4 step, and the value of a single marked source.
statement: A test turns an output off exactly for the sources in its defining set. Nine settings suffice to identify the entire labelled network or its relabeling.
-/
import Definitions.Def_APFSeeker_TheInputsTestedOneAtATimeOnTheOriginalServedRing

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


theorem oneSource (s r : Src) :
    valueOf (pulse s).1 (pulse s).2 r = decide (r = s) := by
  cases r <;> rfl

/-- The calibration here is purely Boolean and applies even to an empty cross. -/
theorem probe (w : Net 8) (s : Src) (i : Fin 8) :
    APFSib.EightMarks.step w (pulse s).1 (pulse s).2 i = true ↔ s ∉ w i := by
  unfold APFSib.EightMarks.step cross
  rw [decide_eq_true_iff]
  constructor
  · intro off mem
    have bad := off s mem
    rw [oneSource] at bad
    simp at bad
  · intro absent r mem
    rw [oneSource]
    exact decide_eq_false (fun e => absent (e ▸ mem))

theorem identify (w v : Net 8)
    (matchAll : ∀ s i, APFSib.EightMarks.step w (pulse s).1 (pulse s).2 i = true ↔
      APFSib.EightMarks.step v (pulse s).1 (pulse s).2 i = true) : w = v := by
  funext i
  apply Finset.ext
  intro s
  have h := matchAll s i
  rw [probe,probe] at h
  exact not_iff_not.mp h

theorem pairCount (i : Fin 8) : (e4Net i).card = 2 := by fin_cases i <;> decide

/-- The relabeling may be unknown. Distinct connections include the external input. -/
theorem recover (w : Net 8) (τ : Equiv.Perm (Fin 8))
    (matchAll : ∀ s i, APFSib.EightMarks.step w (pulse s).1 ((pulse s).2 ∘ τ.symm) (τ i) =
      eightStep (pulse s).1 (pulse s).2 i) :
    relabelNet τ.symm w = e4Net ∧ ∀ i, (w i).card = 2 := by
  have e : relabelNet τ.symm w = e4Net := by
    apply identify
    intro s i
    have eq := step_relabel τ.symm w (pulse s).1 ((pulse s).2 ∘ τ.symm)
    have cancel : ((pulse s).2 ∘ τ.symm) ∘ τ.symm.symm = (pulse s).2 := by
      funext j
      simp
    rw [cancel] at eq
    rw [eq,e4Net_step_is_eightStep]
    exact iff_of_eq (congrArg (fun b => b = true) (matchAll s i))
  refine ⟨e,fun i => ?_⟩
  have two := pairCount (τ.symm i)
  rw [← e,relabelNet,Finset.card_map,Equiv.symm_symm,τ.apply_symm_apply] at two
  exact two

end Seeker.Arity187
