/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_a_free_held_interval_has_a_pair_of_original_holds_exactly_when_it_loses_no_held_difference
title: The whole interval criterion for reversible representatives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: At the common original grid and book with both named places drawn, consider any family of complete histories and one executed interval. With both cuts settled, one pair of holds fits exactly when the four signs together lose no distinction.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_two_holds_reproduce_both_ends_of_every_paid_history_in_the_family

set_option autoImplicit false

namespace Seeker.Physical305
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


variable {I : Type} {hr : Respects C} {b : Bool} {p : I → LocalWord} {x y : I → Room}

/-- A repeated input profile cannot acquire a new split under a single
executed word. No injectivity of the history indexing is required. -/
theorem intervalIff (d : ∀ i, Complete C hr b (p i) (x i))
    (fixed : ∀ i j, (x i).1 = (x j).1)
    (litX : ∀ i, litAt (x i)) (litY : ∀ i, litAt (y i))
    (frame : ∀ i, (y i).1 = (x i).1) (w : LocalWord) (fee : charge w = ∅)
    (runs : ∀ i, Executes step w (x i) (y i)) :
    let q := fun i => (p i).append w
    (∀ i, Complete C hr b (q i) (y i)) ∧
    ((∀ i j, InClass C gTwo (x i) ≠ InClass C gTwo (x j) →
      InClass C gTwo (y i) ≠ InClass C gTwo (y j)) ↔ pairFor hr b p q x y) := by
  intro q
  have e (i : I) : Complete C hr b (q i) (y i) :=
    Time185.addRun C hr b _ _ _ _ (d i) (runs i) (by rw [fee]; exact Finset.empty_subset _)
      (Series150.keepsTask C hr _ _ (frame i) (litY i) (d i).2.2.1)
  refine ⟨e,?_⟩
  rw [← bothWays d e fixed litX litY frame]
  constructor
  · intro law i j
    refine ⟨fun a => ?_,fun a => Classical.byContradiction fun no => law i j no a⟩
    have t := (observableBits (d i) (d j) (fixed i j) (litX i) (litX j)).1.mp a
    have same := litAgree (fixed i j) (litX i) (litX j) t
    exact ((Return297.stable same w).2 _ _ (runs i) (runs j)).2.1 C
  · exact fun law i j => mt (law i j).mpr

theorem settledIff (d : ∀ i, Complete C hr b (p i) (x i))
    (fixed : ∀ i j, (x i).1 = (x j).1)
    (litX : ∀ i, litAt (x i)) (litY : ∀ i, litAt (y i))
    (frame : ∀ i, (y i).1 = (x i).1) (w : LocalWord) (fee : charge w = ∅)
    (runs : ∀ i, Executes step w (x i) (y i))
    (startHeld : ∀ i a, held (context89 (x i).2 a))
    (endHeld : ∀ i a, held (context89 (y i).2 a)) :
    let diff := fun (z t : Room) => ∃ a : Fin 2, ∃ j : Fin 8, (j = 3 ∨ j = 7) ∧
      (context89 z.2 a).2 j ≠ (context89 t.2 a).2 j
    (∀ i j, diff (x i) (x j) → diff (y i) (y j)) ↔
      pairFor hr b p (fun i => (p i).append w) x y := by
  intro diff
  obtain ⟨e,law⟩ := intervalIff d fixed litX litY frame w fee runs
  rw [← law]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have ends := (frame i).trans ((fixed i j).trans (frame j).symm)
  exact imp_congr (atSettled (d i) (d j) (fixed i j) (litX i) (litX j)
    (startHeld i) (startHeld j)).symm
    (atSettled (e i) (e j) ends (litY i) (litY j) (endHeld i) (endHeld j)).symm

end Seeker.Physical305
