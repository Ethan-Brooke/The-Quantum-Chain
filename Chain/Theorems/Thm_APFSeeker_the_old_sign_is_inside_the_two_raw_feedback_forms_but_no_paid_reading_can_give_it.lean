/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_the_old_sign_is_inside_the_two_raw_feedback_forms_but_no_paid_reading_can_give_it
title: The previous sign survives as a raw subexpression on the two orders and has no reading from the paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: The previous sign survives as a raw subexpression on the two orders and has no reading from the paid future. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_returns_to_one_continuation_profile_by_a_word_keeping_no_record_but_cannot_undo_that_word

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- This is a mathematical inspection of syntax. It is not a word. -/
theorem inside :
    ∃ readOld : Form → Bool, ∀ s : Room,
      readOld ((folded s).2.2 0) = value (s.2.2 0) ∧
      readOld ((folded s).2.2 9) = value (s.2.2 9) := by
  refine ⟨fun e => match e with
    | .cross (.beside _ (.cross t)) => value t
    | _ => false, fun _ => ⟨rfl,rfl⟩⟩

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

/-- The second old feedback value agrees with the earlier gate-3 question
    on these two histories. No mathematical predicate of the complete paid
    profile can recover that same value on both. -/
theorem buried (D : Distinction C hr b u v x y) :
    (∃ readOld : Form → Bool,
      (readOld ((folded x).2.2 9) = true ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩) ∧
      (readOld ((folded y).2.2 9) = true ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩)) ∧
    ¬∃ test : (WordFrom Fr gTwo → Prop) → Prop,
      (test (residual C (folded x)) ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩) ∧
      (test (residual C (folded y)) ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩) := by
  constructor
  · obtain ⟨f,h⟩ := inside
    have l : value (x.2.2 9) = true := congrArg Prod.fst D.1.2.2.2
    have r : value (y.2.2 9) = false := congrArg Prod.fst D.2.1.2.2.2
    exact ⟨f,⟨fun _ => D.2.2.2.1.2.1,fun _ => (h x).2.trans l⟩,
      ⟨fun e => False.elim (Bool.false_ne_true (((h y).2.trans r).symm.trans e)),
        fun e => False.elim (D.2.2.2.2.1 e)⟩⟩
  · rintro ⟨test,l,r⟩
    exact Way278.necessary D _ _ test l r (emptyMerge D).2.2.2.1

end Seeker.Raw280
