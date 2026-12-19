/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_both_original_rings_are_recoverable_as_raw_expressions_inside_the_written_forms
title: Both original rings are recoverable as raw expressions inside the written forms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: Both original rings are recoverable as raw expressions inside the written forms. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheInnerCopyInTheSelectionWireAndTheTwoOriginalArrivals

set_option autoImplicit false

namespace Seeker.Return297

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
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)
open Seeker.Fold296
open APFOne.ReturnTest
open APFOne.FieldContinuation (terminal Tree answer)

theorem inside (s : Room) : priorCells (result s) = s.2.2 := by
  funext j
  fin_cases j <;> rfl

theorem recoverInterior (s t : Room) :
    result s = result t ↔ s.1 = t.1 ∧ s.2.1 1 = t.2.1 1 ∧ s.2.2 = t.2.2 := by
  constructor
  · intro e
    have grid := congrArg Prod.fst e
    have cell := congrArg (fun r : Room => r.2.1 1) e
    exact ⟨grid,cell,
      (inside s).symm.trans ((congrArg priorCells e).trans (inside t))⟩
  · rcases s with ⟨g,x,p⟩
    rcases t with ⟨h,y,q⟩
    intro hx
    obtain ⟨e,u,v⟩ : g = h ∧ x 1 = y 1 ∧ p = q := hx
    subst h
    subst q
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      fin_cases i
      · rfl
      · exact u
    · funext i
      fin_cases i <;> rfl

end Seeker.Return297
