/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_the_same_native_feedback_sweep_executes_after_every_served_cut_on_the_original_three_keys
title: Every finite repetition after the original cut executes and preserves the whole task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Every finite repetition after the original cut executes and preserves the whole task. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_partner_gates_raise_the_sign_with_no_new_record_and_preserve_the_common_orientation

set_option autoImplicit false

namespace Seeker.Raw285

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
open Seeker.Response284

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r : Stage}

theorem feedCut (h : cut C hr b w s r) :
    cut C hr b (w.append echo) (feed s) (level r) := by
  obtain ⟨a,g,t,j,k⟩ := actualFeed s (h.2.1 0)
  have cheap : charge echo ⊆ keys := by rw [noKey]; exact Finset.empty_subset _
  have lit : ∀ i, value ((feed s).2.1 i) = true := by rw [t]; exact h.2.1
  have task := Series150.keepsTask C hr s (feed s) g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 a cheap task,lit,
    k.trans (congrArg level h.2.2.1),j.trans h.2.2.2⟩

theorem oneTick (h : cut C hr b w s r) :
    cut C hr b (w.append (atom false)) (advance false s) (command false r) := by
  obtain ⟨a,c,g,t,j,k⟩ := one false s (h.2.1 0)
  have cheap : charge (atom false) ⊆ keys := by rw [c]; exact Finset.empty_subset _
  have lit : ∀ i, value ((advance false s).2.1 i) = true := by rw [t]; exact h.2.1
  have task := Series150.keepsTask C hr s (advance false s) g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 a cheap task,lit,
    k.trans (congrArg (command false) h.2.2.1),j.trans h.2.2.2⟩

theorem seriesCut (h : cut C hr b w s r) (n : ℕ) :
    cut C hr b (w.append (series n)) (receiving n s) (respond n r) := by
  induction n generalizing s w r with
  | zero =>
    have e := continueCut h []
    exact e
  | succ n ih =>
    rw [series,← Word.append_assoc,← Word.append_assoc]
    exact ih (feedCut (oneTick h))

theorem emptySeries (n : ℕ) : charge (series n) = ∅ := by
  have z : charge (atom false) = ∅ := by
    change keptFrag _ _ _ (tick 0) ∪ ∅ = ∅
    rw [Split150.keptTick,Finset.empty_union]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,charge_append,charge_append,z,noKey,ih,Finset.empty_union,Finset.empty_union]

theorem grid (n : ℕ) (s : Room) : (receiving n s).1 = s.1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [receiving,ih]
    rfl

end Seeker.Raw285
