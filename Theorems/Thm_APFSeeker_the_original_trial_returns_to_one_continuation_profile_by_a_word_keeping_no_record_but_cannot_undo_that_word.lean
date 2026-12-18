/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_the_original_trial_returns_to_one_continuation_profile_by_a_word_keeping_no_record_but_cannot_undo_that_word
title: The original paid trial with two alternative returns has one future after either return and different raw costs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: The original paid trial with two alternative returns has one future after either return and different raw costs. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoReturnsOnTheOriginalPaidOrderTrial
import Theorems.Thm_APFSeeker_the_installed_K2_reverse_would_preserve_the_old_answer_so_the_empty_wire_is_no_hold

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

open APFPaper5.K2 (IsAdmittedReverse)

theorem answered {C : NNReal} {hr : Respects C} {b : Bool} {u : LocalWord} {x : Room}
    (e : served C hr b u x (0,0)) : Complete C hr b (offer u) x :=
  (fixedRead e).2.1 rfl

theorem both {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
    (h : served C hr b w s (0,0)) (k : source s = s) (n : ℕ) :
    Both C hr b w s n := by
  obtain ⟨d,plain,l,r⟩ := alternatives h k n
  have a := foldPaid d.1
  have c := foldPaid d.2.1
  have grid : (leftEnd s n).1 = (room101 n s).1 :=
    Way278.flightEq (mirror (jRoom s)) s (Eq.refl s.1) n
  exact ⟨d,Way278.receiver d,plain,rfl,l,r,rawDifference d,a,c,emptyMerge d,
    equalAtZero a plain grid,equalAtZero c plain (d.2.2.1.symm.trans grid),
    answered a,answered c,noInverse d⟩

/-- The whole original source, the no-order reference, two actual alternatives
    and both kinds of return. All the priced histories share the old keys. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let s := source home
    let w := (startLeg 0 0).append resetWord
    served C hr b w s (0,0) ∧ charge foldWord = ∅ ∧
    charge resetWord = Finset.univ.map (inrE gTwo) ∧
    ∀ n : ℕ, Both C hr b w s n := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  have paid := resetPaid h
  exact ⟨first,paid,free,charged,both paid (Source279.fixed home)⟩

end Seeker.Raw280
