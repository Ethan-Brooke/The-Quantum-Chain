/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_fourth_low_step_lowers_the_first_sign_without_changing_a_recorded_side
title: The fourth low step lowers the first sign without changing a recorded side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The first-ring tick of Seeker 150, the commands of Seeker 188 and the original no-record law.
statement: A low update after three low updates following one high update leaves all original
 distinctions fixed but turns the first sign off. No original record reads that sign on all states.
-/
import Definitions.Def_APFSeeker_InterruptionsOfTheKnockOnTheFirstRing

set_option autoImplicit false

namespace Seeker.Withdraw191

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

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)

/-- A single native update witnesses the difference between a sign and the original
    recorded distinctions. The same two cuts arise from any phase-zero start. -/
theorem lowDrop (s : Room) (hs : atPhase 0 s 0) :
    let x := result s (pulse 3)
    let y := result s (pulse 4)
    Executes step (.single (tick 0)) x y ∧
    charge (.single (tick 0)) = ∅ ∧
    (context89 x.2 0).2 3 = true ∧ (context89 y.2 0).2 3 = false ∧
    ∀ f, Delta gTwo f → f y = f x := by
  let x := result s (pulse 3)
  let y := result s (pulse 4)
  have go : Executes step (.single (tick 0)) x y := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have free : charge (.single (tick 0)) = ∅ := by
    change keptFrag gTwo gTwo gTwo (tick 0) ∪ ∅ = ∅
    rw [Split150.keptTick,Finset.empty_union]
  have showSign (k : ℕ) :
      (context89 (result s (pulse k)).2 0).2 3 = run (eight 0) (pulse k) 3 := by
    have h := (Origin188.along (pulse k) s (eight 0) hs).2.2.2.2.2
    exact congrFun (congrArg Prod.snd h) 3
  exact ⟨go,free,(showSign 3).trans (by decide +kernel),(showSign 4).trans (by decide +kernel),
    a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
      gTwo (.single (tick 0)) x y free go⟩

theorem noSignDelta : ¬ Delta gTwo (fun z => (context89 z.2 0).2 3) := by
  let p := (input 0,eight 0)
  let s : Room := (home.1,memory94 p p)
  have hs : atPhase 0 s 0 := (decode94 p p).1
  obtain ⟨_,_,high,low,same⟩ := lowDrop s hs
  intro h
  exact Bool.false_ne_true (low.symm.trans ((same _ h).trans high))

theorem noSignRecord (r : Rec gTwo) : ¬ Reads gTwo r (fun z => (context89 z.2 0).2 3) := by
  rintro (⟨d,h,_⟩ | ⟨i,h,_⟩)
  · exact noSignDelta (.inl ⟨d,h⟩)
  · exact noSignDelta (.inr ⟨i,h⟩)

end Seeker.Withdraw191
