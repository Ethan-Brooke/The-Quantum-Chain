/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_the_sign_tests_execute_and_restore_the_profile_on_the_original_budget
title: The sign tests execute and restore the profile on the original budget
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: The sign tests execute and restore the profile on the original budget. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_checks_resolve_the_remaining_sign_and_one_fixed_local_permutation_cannot
import Theorems.Thm_APFSeeker_the_product_and_matrix_determine_which_one_check_separates_the_opposite_lifts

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem closed (h : served C hr b w s a) {ks : List (Option Bool)}
    (e : run motion ks a = a) :
    served C hr b (buildWord ks w a) (run update ks s) a ∧
    Withdraw191.joined C hr b w (buildWord ks w a) s (run update ks s) := by
  have z := (agree h ks a).2 rfl
  rw [e] at z
  exact ⟨z,coincide h z (preserved ks s).1.symm⟩

theorem either (h : served C hr b w s a) (d : Pair) (e : view a = view d) :
    (ready C b (buildWord two w d) ↔ d = a) ∧
    (ready C b (buildWord (one (timing (view d))) w d) ↔ d = a) := by
  rw [← e]
  exact ⟨(agree h two d).1.trans (twoIff a d e),
    (agree h _ d).1.trans (single a d e)⟩

theorem sign (h : served C hr b w s a) :
    (∀ d : Pair, view a = view d →
      (ready C b (buildWord two w d) ↔ d = a) ∧
      (ready C b (buildWord (one (timing (view d))) w d) ↔ d = a)) ∧
    (served C hr b (buildWord two w a) (run update two s) a ∧
      Withdraw191.joined C hr b w (buildWord two w a) s (run update two s)) ∧
    ∀ t, served C hr b (buildWord (one t) w a) (run update (one t) s) a ∧
      Withdraw191.joined C hr b w (buildWord (one t) w a) s (run update (one t) s) :=
  ⟨either h,closed h (back a).1,fun t => closed h ((back a).2 t)⟩

end Seeker.Switch295
