/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_all_four_references_fit_the_occupied_place_predicate
title: All four references fit the occupied place predicate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: All four references fit the occupied place predicate. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_home_trial_aligns_without_a_supplied_phase_and_can_move_off_again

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

theorem place (h : served C hr b w s a) : occupied s.2 := by
  intro i
  unfold APFMark.Inside.sideAt
  rw [h.2.1 i]
  rfl

theorem allTurns {i : Fin 4} (h : served C hr b w s (i,3)) (j : Fin 4) :
    ∃ (v : LocalWord) (t : Room), served C hr b v t (i,j) ∧ t.1 = s.1 := by
  have r : served C hr b (w.append (nativeWord 1)) (after 1 s) (i,0) := secondPaid h
  have t := secondPaid r
  have u := secondPaid t
  have cases4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases cases4 j with rfl|rfl|rfl|rfl
  · exact ⟨_,_,r,rfl⟩
  · exact ⟨_,_,t,rfl⟩
  · exact ⟨_,_,u,rfl⟩
  · exact ⟨_,_,h,rfl⟩

theorem four (h : served C hr b w s a) (j : Fin 4) :
    ∃ (v : LocalWord) (y : Room), served C hr b v y (a.1,j) ∧
      y.1 = s.1 ∧ occupied y.2 ∧
      (raw (Domain089.afterService89 y.2).2 ↔ j = 3) ∧
      (fits C b v ↔ j = 3) := by
  obtain ⟨r,t,_⟩ := fromAny h 0
  obtain ⟨v,y,k,g⟩ := allTurns r j
  exact ⟨v,y,k,g.trans t,place k,(source _).trans (sign k.2.2),fitIff k⟩

end Seeker.Home293
