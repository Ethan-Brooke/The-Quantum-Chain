/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_one_fixed_run_of_ring_moves_preserves_the_earlier_paid_answer_and_never_settles_both_orders_to_the_reference
title: One fixed sequence keeps the earlier distinction on either actual order with the whole original bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: One fixed sequence keeps the earlier distinction on either actual order with the whole original bill. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_two_orders_can_each_be_settled_by_one_knock_and_undone_by_three_but_neither_has_a_raw_reverse
import Theorems.Thm_APFSeeker_a_run_with_a_knock_grows_the_raw_feedback_pair_and_only_identity_can_have_a_native_reverse
import Theorems.Thm_APFSeeker_the_same_paid_test_recovers_the_old_answer_after_any_fixed_run_on_the_two_actual_orders

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem onSource {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
    (h : served C hr b w s (0,0)) (k : source s = s) (n : ℕ) :
      let z := room101 n s
      let l := leftWord w n
      let r := rightWord w n
      let a := leftEnd s n
      let d := rightEnd s n
      Distinction C hr b l r a d ∧
      served C hr b (w.append (laps101 n)) z (0,0) ∧
      served C hr b (l.append resetWord) z (0,0) ∧
      served C hr b (r.append resetWord) z (0,0) ∧
      joined C hr b (l.append (nativeWord 1)) (w.append (laps101 n)) (after 1 a) z ∧
      joined C hr b (r.append (nativeWord 0)) (w.append (laps101 n)) (after 0 d) z ∧
      (∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g p k => k ∈ resource g p) step resetWord q) ∧
      ∀ t : List Move, residual C (run t a) ≠ residual C (run t d) := by
  obtain ⟨d,plain,l,r⟩ := alternatives h k n
  have ret := returns d
  have g : (leftEnd s n).1 = (room101 n s).1 :=
    Way278.flightEq (mirror (jRoom s)) s (Eq.refl s.1) n
  have pair := Source279.restore s n
  rw [k] at pair
  exact ⟨d,plain,l,r,Raw280.equalAtZero ret.1 plain g,
    Raw280.equalAtZero ret.2.1 plain (d.2.2.1.symm.trans g),
    (literal d plain pair.1 pair.2).2.2,preserved d⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let s := source home
    let w := (startLeg 0 0).append resetWord
    served C hr b w s (0,0) ∧
    ∀ n : ℕ,
      let z := room101 n s
      let l := leftWord w n
      let r := rightWord w n
      let a := leftEnd s n
      let d := rightEnd s n
      Distinction C hr b l r a d ∧
      served C hr b (w.append (laps101 n)) z (0,0) ∧
      served C hr b (l.append resetWord) z (0,0) ∧
      served C hr b (r.append resetWord) z (0,0) ∧
      joined C hr b (l.append (nativeWord 1)) (w.append (laps101 n)) (after 1 a) z ∧
      joined C hr b (r.append (nativeWord 0)) (w.append (laps101 n)) (after 0 d) z ∧
      (∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g p k => k ∈ resource g p) step resetWord q) ∧
      ∀ t : List Move, residual C (run t a) ≠ residual C (run t d) := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  have paid := resetPaid h
  exact ⟨first,paid,onSource paid (Source279.fixed home)⟩

end Seeker.Own281
