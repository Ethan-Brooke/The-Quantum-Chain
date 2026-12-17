/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_fixed_native_selection_and_original_service_run_with_the_complete_three_key_bill
title: One setting independent word from the entrance includes original service and the full budget
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: One setting independent word from the entrance includes original service and the full budget. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_prefix_delivers_the_exact_table_if_and_only_if_the_source_sign_agrees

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

/-- The entire word through the original service is independent of both
the sign on the field and the initial mark memory. -/
theorem named247 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ z : Room, Executes step timed s (take s) ∧ stable (take s) ∧
      Executes step twiceHere (take s) z ∧ stable z ∧ z.1 = s.1 ∧
      (fitsInput (pairOf (native (take s).2) (native z.2)) i ↔ tag s = i) ∧
      Executes step (reset.append (FieldLap130.lap false)) z (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,served⟩ ∧
      history C hr s served (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨own,pr,word,_⟩ := oldHistory C hc hr i m
  obtain ⟨z,a,b,c,d,g,e,k,u⟩ := sampleLaw s
  have book : ∀ r, z.1.1 r = false := by rw [g]; exact fun _ => rfl
  have grid : z.1.2 = inlet p := congrArg Prod.snd g
  exact ⟨own,pr,word,z,a,b,c,d,g,u i,closeNow C hc hr p
    ⟨(oldControl i).1,(oldControl i).2.1⟩ sample e k book grid⟩

end Seeker.Timing247
