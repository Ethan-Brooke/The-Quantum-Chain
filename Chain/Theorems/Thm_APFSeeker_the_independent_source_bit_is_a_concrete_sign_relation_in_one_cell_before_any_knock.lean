/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_independent_source_bit_is_a_concrete_sign_relation_in_one_cell_before_any_knock
title: The sign test is already a raw coordinate of the incoming field but no decision tree can read it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The sign test is already a raw coordinate of the incoming field but no decision tree can read it. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierGridCornerAndTheSingleRingDelay
import Theorems.Thm_APFSeeker_the_timing_cannot_be_selected_from_the_common_incoming_class_by_an_adaptive_policy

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

theorem rawCorner (m : Memory) (i : Bool) :
    let s := source m (factors i i)
    (corner s).1.r = (if i then -1 else 1) ∧
    (corner s).2.r = -1 ∧ relative s = i := by
  cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem noFieldRead (m : Memory) (t : FieldContinuation.Tree Bool gTwo) :
    ¬ ∀ i : Bool, let s := source m (factors i i)
       FieldContinuation.answer t s = relative s := by
  intro h
  exact missingBit t m id (fun i => (h i).trans (rawCorner m i).2.2)

/-- The two comparisons are indexed before copying and
before the original writer. Both sides of this equality use input data only. -/
theorem exactSource (P : Memory → Bool → Prop) :
    (∀ m i, P m i → let s := source m (factors i i)
      ∃ z, Executes step sample s z ∧
        fitsInput (pairOf (native (take s).2) (native z.2)) i) ↔
    (∀ m i, P m i → let s := source m (factors i i)
      tag s = relative s) := by
  constructor
  · intro h m i p
    obtain ⟨z,e,g⟩ := h m i p
    obtain ⟨y,_,_,_,_,_,u,_,r⟩ := sampleLaw (source m (factors i i))
    have mem := (First224.separate sample e u).1 rfl
    rw [mem] at g
    exact ((r i).mp g).trans (rawCorner m i).2.2.symm
  · intro h m i p
    obtain ⟨y,_,_,_,_,_,u,_,r⟩ := sampleLaw (source m (factors i i))
    exact ⟨y,u,(r i).mpr ((h m i p).trans (rawCorner m i).2.2)⟩

end Seeker.Timing247
