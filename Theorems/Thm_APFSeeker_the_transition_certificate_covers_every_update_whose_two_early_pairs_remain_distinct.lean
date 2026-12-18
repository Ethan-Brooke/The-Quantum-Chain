/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_transition_certificate_covers_every_update_whose_two_early_pairs_remain_distinct
title: The checked gate bits identify each successor on every still separated path
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The checked gate bits identify each successor on every still separated path. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_each_update_in_the_three_start_table_goes_to_its_child_or_identifies_a_pair

set_option autoImplicit false

namespace Seeker.Response284

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem transition (b : Bool) (i : Idx) (h : separate (drive [false] (row b i))) :
    live (drive [false] (row b i)) (depth i + 1) := by
  obtain ⟨k,j,eq⟩ : ∃ k j, edge b i = (k,j) := ⟨_,_,rfl⟩
  have u := edges b i
  rcases k with _|⟨_|⟨_|⟨_|k⟩⟩⟩
  · simp only [test,eq,Bool.and_eq_true,beq_iff_eq] at u
    refine ⟨b,j,?_,(u 0).2⟩
    exact Prod.ext (Prod.ext rfl (funext (fun v => (u v).1.1.1)))
      (Prod.ext (Prod.ext rfl (funext (fun v => (u v).1.1.2)))
        (Prod.ext rfl (funext (fun v => (u v).1.2))))
  · simp only [test,eq,beq_iff_eq] at u
    exact False.elim (h.1 (Prod.ext rfl (funext u)))
  · simp only [test,eq,beq_iff_eq] at u
    exact False.elim (h.2.1 (Prod.ext rfl (funext u)))
  · simp only [test,eq,beq_iff_eq] at u
    exact False.elim (h.2.2.1 (Prod.ext rfl (funext u)))
  · simp only [test,eq,beq_iff_eq] at u
    exact False.elim (h.2.2.2 (Prod.ext rfl (funext u)))

end Seeker.Response284
