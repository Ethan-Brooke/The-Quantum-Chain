/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_timing_cannot_be_selected_from_the_common_incoming_class_by_an_adaptive_policy
title: The timing decision needs source information additional to the old common class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The timing decision needs source information additional to the old common class. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_old_inputs_stay_paired_through_every_branch_of_a_native_decision_tree
import Theorems.Thm_APFSeeker_the_fixed_native_selection_and_original_service_run_with_the_complete_three_key_bill

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open APFOne.FieldContinuation (Tree)

/-- Allow a finite policy to return an arbitrary prefix up to the proposed
sample. A successful path that did useful work may return its entire prefix.
No charge restriction is needed for the contradiction. -/
theorem noAdaptiveCut (m : Memory) (t : Tree W gTwo) :
    ¬ ∀ i : Bool, let s := source m (factors i i)
      ∃ u z : Room, Executes step (FieldContinuation.answer t s) s u ∧ stable u ∧
        Executes step twiceHere u z ∧ fitsInput (pairOf (native u.2) (native z.2)) i := by
  intro h
  obtain ⟨u,z,a,b,c,d⟩ := h false
  obtain ⟨v,w,e,_,f,g⟩ := h true
  rw [oldPolicy t m] at a
  have eq := (First224.separate _ a e).1 rfl
  have eq' := (First224.separate _ c f).1 eq
  rw [← eq,← eq'] at g
  have k := (shown u z b c).2
  rw [k] at d g
  have a₀ := (required _ _ _).mp d
  have a₁ := (required _ _ _).mp g
  exact Bool.false_ne_true ((timedIff _ false true).mp (a₀.symm.trans a₁))

theorem missingBit {A : Type} (t : Tree A gTwo) (m : Memory) (choose : A → Bool) :
    ¬ ∀ i : Bool, choose (FieldContinuation.answer t (source m (factors i i))) = i := by
  intro h
  exact Bool.false_ne_true ((h false).symm.trans
    ((congrArg choose (oldPolicy t m)).trans (h true)))

/-- A source may restrict the two possible earlier representatives. For the
explicit mark selector, correctness on its entire domain is exactly one
preparation requirement, expressed before any writer or output comparison. -/
theorem sourceRequirement (P : Memory → Bool → Prop) :
    (∀ m i, P m i → let s := source m (factors i i)
      ∃ z, Executes step sample s z ∧
        fitsInput (pairOf (native (take s).2) (native z.2)) i) ↔
    (∀ m i, P m i → tag (source m (factors true true)) = i) := by
  have inv (m : Memory) (i : Bool) :
      tag (source m (factors i i)) = tag (source m (factors true true)) := by
    have v := (Raw243.equalMarks 0 (source m (factors i i))
      (source m (factors true true)) rfl).1
    exact congrArg (fun a : Memory =>
      ((readD (context89 a 0)).1 == (readD (context89 a 1)).1)) v
  constructor
  · intro h m i p
    obtain ⟨z,e,g⟩ := h m i p
    obtain ⟨y,_,_,_,_,_,u,_,r⟩ := sampleLaw (source m (factors i i))
    have mem := (First224.separate sample e u).1 rfl
    rw [mem] at g
    exact (inv m i).symm.trans ((r i).mp g)
  · intro h m i p
    obtain ⟨y,_,_,_,_,_,u,_,r⟩ := sampleLaw (source m (factors i i))
    exact ⟨y,u,(r i).mpr ((inv m i).trans (h m i p))⟩

end Seeker.Timing247
