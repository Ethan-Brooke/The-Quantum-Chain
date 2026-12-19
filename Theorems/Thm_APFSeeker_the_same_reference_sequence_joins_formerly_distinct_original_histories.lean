/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_same_reference_sequence_joins_formerly_distinct_original_histories
title: The same reference sequence joins formerly distinct original histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The same reference sequence joins formerly distinct original histories. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_all_four_references_fit_the_occupied_place_predicate
import Theorems.Thm_APFSeeker_calibration_removes_an_actual_earlier_difference_in_paid_admission

set_option autoImplicit false

namespace Seeker.Home293

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem alternatives (h : served C hr b w s a) :
    ∃ (v u : LocalWord) (x y : Room),
      served C hr b v x (a.1,3) ∧ served C hr b u y (a.1,0) ∧
      x.1 = y.1 ∧ context89 x.2 0 = context89 y.2 0 ∧
      occupied x.2 ∧ occupied y.2 ∧
      raw (Domain089.afterService89 x.2).2 ∧ ¬ raw (Domain089.afterService89 y.2).2 ∧
      ready C b (inspect v) ∧ ¬ ready C b (inspect u) ∧
      Withdraw191.joined C hr b (again v 3) (again u 3) (reached x 3) (reached y 3) := by
  obtain ⟨v,x,l,g,p,e,_⟩ := four h 3
  obtain ⟨u,y,r,k,t,d,_⟩ := four h 0
  have grid := g.trans k.symm
  have ne : (0 : Fin 4) ≠ 3 := by decide
  have ctx : context89 x.2 0 = context89 y.2 0 := Eq.trans l.2.2.1 (Eq.symm r.2.2.1)
  exact ⟨v,u,x,y,l,r,grid,ctx,p,t,e.mpr rfl,
    fun z => ne (d.mp z),(observe l).1.mpr rfl,fun z => ne ((observe r).1.mp z),
    merge l r grid rfl⟩

end Seeker.Home293
