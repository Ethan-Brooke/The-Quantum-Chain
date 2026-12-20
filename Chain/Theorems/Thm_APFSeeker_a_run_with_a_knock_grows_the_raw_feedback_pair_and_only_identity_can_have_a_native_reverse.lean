/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_a_run_with_a_knock_grows_the_raw_feedback_pair_and_only_identity_can_have_a_native_reverse
title: Any knock grows the two feedback forms and only an identity action can have an admitted raw reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Any knock grows the two feedback forms and only an identity action can have an admitted raw reverse. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_installed_reverse_fixes_both_original_feedback_forms_even_when_the_forward_word_is_charged
import Theorems.Thm_APFSeeker_every_move_of_the_two_rings_acts_on_the_actual_context_and_the_original_paid_trial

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

theorem executes (t : List Move) (s : Room) : Executes step (spell t) s (run t s) := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    rw [spell,run,executes_append]
    refine ⟨_,ih,?_⟩
    cases m with
    | knock k => exact Knock132.nativeRuns k _
    | exch σ =>
      by_cases e : σ 0 = 0
      · rw [letter,stepRoom,if_pos e,if_pos e]
        rfl
      · rw [letter,stepRoom,if_neg e,if_neg e]
        exact exchangeRuns _

theorem twice (s : Room) : exchangeRoom (exchangeRoom s) = s := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change (fun j : Fin 18 => (exchangeRoom (exchangeRoom s)).2.2 j) j = _
  fin_cases j <;> rfl

theorem depth (t : List Move) (s : Room) :
    sizeOf ((run t s).2.2 0) + sizeOf ((run t s).2.2 9) =
      sizeOf (s.2.2 0) + sizeOf (s.2.2 9) +
      t.countP (fun m => match m with | .knock _ => true | .exch _ => false) := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    cases m with
    | knock k =>
      rw [List.countP_cons]
      have c (z : Form) : sizeOf (Form.cross z) = 1 + sizeOf z := by rfl
      fin_cases k
      · change sizeOf (Form.cross ((run t s).2.2 0)) + sizeOf ((run t s).2.2 9) = _
        rw [c]
        simp only [if_true]
        omega
      · change sizeOf ((run t s).2.2 0) + sizeOf (Form.cross ((run t s).2.2 9)) = _
        rw [c]
        simp only [if_true]
        omega
    | exch σ =>
      simp only [run,stepRoom,List.countP_cons,Bool.false_eq_true,if_false,Nat.add_zero]
      split
      · exact ih
      · exact (Nat.add_comm _ _).trans ih

theorem alternativesRaw (t : List Move) :
    (∀ s, run t s = s) ∨ (∀ s, run t s = exchangeRoom s) ∨
    (∀ s, (run t s).2.2 0 ≠ .blank ∨ (run t s).2.2 9 ≠ .blank) := by
  induction t with
  | nil => exact Or.inl fun _ => rfl
  | cons m t ih =>
    cases m with
    | knock k =>
      right
      right
      intro s
      fin_cases k
      · left
        change Form.cross _ ≠ Form.blank
        nofun
      · right
        change Form.cross _ ≠ Form.blank
        nofun
    | exch σ =>
      by_cases e : σ 0 = 0
      · simpa only [run,stepRoom,if_pos e] using ih
      · simp only [run,stepRoom,if_neg e]
        rcases ih with a|a|a
        · exact Or.inr (Or.inl fun s => congrArg exchangeRoom (a s))
        · exact Or.inl fun s => (congrArg exchangeRoom (a s)).trans (twice s)
        · exact Or.inr (Or.inr fun s => (a s).symm)

theorem rawIdentity {C : NNReal} (t : List Move) (q : LocalWord)
    (rev : IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step (spell t) q) : ∀ s, run t s = s := by
  rcases alternativesRaw t with ok|swap|bad
  · exact ok
  · intro s
    let x : Room := (s.1, (fun _ => .blank), fun i =>
      if i.val = 0 then .blank else .cross .blank)
    have e := (fixed rev (executes t x)).1
    rw [swap] at e
    change Form.blank = Form.cross Form.blank at e
    contradiction
  · intro s
    let x : Room := (s.1,(fun _ => .blank),fun _ => .blank)
    obtain ⟨_,_,f,g,runs,_,_,inv⟩ := rev
    have e : run t (g x) = x := ((runs _ _).mp (executes t (g x))).trans (inv x)
    have h := bad (g x)
    rw [e] at h
    exact False.elim (h.elim (fun n => n rfl) (fun n => n rfl))

end Seeker.Own281
