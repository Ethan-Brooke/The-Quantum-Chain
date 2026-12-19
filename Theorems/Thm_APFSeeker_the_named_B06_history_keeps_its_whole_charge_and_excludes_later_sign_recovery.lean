/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_the_named_B06_history_keeps_its_whole_charge_and_excludes_later_sign_recovery
title: The named B06 history keeps its whole charge and excludes later sign recovery
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: The named B06 history keeps its whole charge and excludes later sign recovery. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_no_admitted_later_interaction_recovers_the_sign_or_restores_both_earlier_profiles
import Theorems.Thm_APFSeeker_four_more_native_knocks_restore_the_held_profile_without_recovering_the_old_sign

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem auxiliary (h : served C hr b w s a) (n : ℕ) {A : Type} (i j : A) (D : NNReal) :
    (∃ f : A → APFB01.PhysicalState (InClass D gTwo) → Bool,
      f i (Return.cls D (cut s n true)) = insideAnswer (cut s n true) ∧
      f j (Return.cls D (cut s n false)) = insideAnswer (cut s n false)) ↔ i ≠ j :=
  extraData (u := .nil gTwo) (sealedPair h n) (unlike h n) rfl rfl D i j

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p q : V3) :
    ∃ d : Pair, ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home d ∧
      ∀ n : ℕ,
        let f := startLeg 0 0
        let x := cut home n true
        let y := cut home n false
        Withdraw191.joined C hr b (history f n true) (history f n false) x y ∧
        insideAnswer x ≠ insideAnswer y ∧
        stillAlike x y ∧
        (∀ t : Tree Bool gTwo, ¬ ∀ k, answer t (cut home n k) =
          Switch295.indicator (afterTwo d k)) ∧
        (∀ u : LocalWord, ¬ ∀ k, ∃ z, Executes step u (cut home n k) z ∧
          Return.cls C z = Return.cls C (arrived home n k)) ∧
        ∀ k : Bool,
          let r := arrived home n k
          let z := cut home n k
          let u := history f n k
          served C hr b (before f n k) r (afterTwo d k) ∧
          (ready C b (Switch295.direct (before f n k) true) ↔ true = insideAnswer z) ∧
          priorCells z = r.2.2 ∧
          (Track294.joint (select (afterTwo d k)) = Track294.joint (afterTwo d k) ∧
            matrixOf (asOne z) = matrixOf (asOne r)) ∧
          ∀ i, Withdraw191.joined C hr b u (twiceWord (twiceWord u i) i) z
            (twiceRoom (twiceRoom z i) i) := by
  obtain ⟨d,e⟩ := originalPair C hc hr
  refine ⟨d, fun b => ⟨(e b).1,(e b).2,?_⟩⟩
  intro n
  have z := (e b).2
  exact ⟨(bothTasks z n).1,unlike z n,sealedPair z n,excluded z n,noBack z n,
    fun k => ⟨(acrossAll z n k).1,(arms z n k).2,inside _,
      maintains (acrossAll z n k).1 p q,fun i => (afterCycle z n k i).1⟩⟩

end Seeker.Return297
