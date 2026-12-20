/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_any_fixed_width_binary_code_for_all_the_held_pairs_needs_at_least_four_bits
title: Any fixed width binary code for all the held pairs needs at least four bits
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Any fixed width binary code for all the held pairs needs at least four bits. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_four_binary_checks_separate_all_pairs_and_the_last_move_restores_both_headings

set_option autoImplicit false

namespace Seeker.Switch295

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

theorem lower {n : ℕ} (f : Pair → Fin n → Bool) (h : Function.Injective f) : 4 ≤ n := by
  have sz := Fintype.card_le_of_injective f h
  have bound : 16 ≤ 2^n := by
    simpa only [Pair,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_bool] using sz
  by_contra! e
  interval_cases n <;> revert bound <;> decide

theorem distinguishes : Function.Injective (answers script) := by
  intro a d h
  exact (unique d a).mp h

theorem sharp : (∀ a, (answers script a).length = 4) ∧
    ∀ n : ℕ, n < 4 → ∀ f : Pair → Fin n → Bool, ¬ Function.Injective f :=
  ⟨width,fun _ e f h => (not_le.mpr e) (lower f h)⟩

end Seeker.Switch295
