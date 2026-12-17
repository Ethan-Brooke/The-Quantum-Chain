/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_whole_service_allows_each_held_sign_and_only_one_matches_the_inlet
title: Full service admits either sign for every packet while only one matches the table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: Full service admits either sign for every packet while only one matches the table. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_fixed_native_selection_and_original_service_run_with_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_the_old_canonical_memories_realize_both_signs_on_each_incoming_grid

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

open Seeker.Five097 (canonical97)

/-- All four combinations are positive trials, with the same original joint
protocol member. The uncorrelated combinations serve too. -/
theorem control247 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (x : D) (b i : Bool) :
    let p := factors i i
    let s := source (canonical97 (aim x b) x) p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    tag s = b ∧
    ∃ z : Room, Executes step timed s (take s) ∧ stable (take s) ∧
      Executes step twiceHere (take s) z ∧ stable z ∧ z.1 = s.1 ∧
      (fitsInput (pairOf (native (take s).2) (native z.2)) i ↔ b = i) ∧
      Executes step (reset.append (FieldLap130.lap false)) z (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,served⟩ ∧
      history C hr s served (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨o,j,w,z,r,h,e,k,g,iff,rest⟩ :=
    named247 C hc hr (canonical97 (aim x b) x) i
  have f := bothSigns (factors i i) x b
  exact ⟨o,j,w,f,z,r,h,e,k,g,iff.trans (iff_of_eq (congrArg (fun y => y = i) f)),rest⟩

end Seeker.Timing247
