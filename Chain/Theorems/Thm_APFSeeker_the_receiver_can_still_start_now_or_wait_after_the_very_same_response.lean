/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_receiver_can_still_start_now_or_wait_after_the_very_same_response
title: Both clock offers execute from one literal receiver response with the original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: Both clock offers execute from one literal receiver response with the original task. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ClockAfterFeedback260
import Theorems.Thm_APFSeeker_the_actual_serving_trial_runs_after_either_feedback_cut

set_option autoImplicit false

namespace Seeker.Feed260

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)
open Seeker.Write259 (cleared focused)
open Seeker.Relay196 (bank present)
open Seeker.Drive197 (endRoom)
open Seeker.Knock132 (after)
open Seeker.Timing247 (aim)
open Seeker.Raw243 (native headings)
open Seeker.Domain089 (context89)
open Seeker.Frame194 (paired reading)
open Seeker.RingTest (readD)
open Seeker.Relay196 (members reopened)
open Seeker.Drive197 (lit loaded toggle)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (famSum)
open APFMark.Inside (signZ drawCell)
open LawsOfForm (value)

theorem sendRun (m : Memory) :
    Executes step initialResponse (src m) (settledResponse m) ∧
    charge initialResponse ⊆ keys ∧ (settledResponse m).1 = (src m).1 :=
  feedbackRun (src m) false true

theorem common (m : Memory) (w : W) (i : Bool)
    (run : Executes step w (settledResponse m) (settledResponse m))
    (k : charge w ⊆ keys) :
    let p := (((initialResponse.append w).append (pause i)).append reset).append
      (FieldLap130.lap false)
    Executes step p (src m) (focused m i) ∧ charge p ⊆ keys := by
  intro p
  let t := settledResponse m
  obtain ⟨r,a,b⟩ := sendRun m
  have eq : ((atTime i t).1,named83) = cleared m i :=
    congrArg (fun g => (g,named83)) (Gate258.sameTime t (src m) b i)
  have z : Executes step reset (atTime i t) (cleared m i) := eq ▸ (resetRun _).1
  constructor
  · dsimp only [p]
    rw [executes_append]
    refine ⟨cleared m i,?_,FieldLap130.run false _⟩
    rw [executes_append]
    refine ⟨atTime i t,?_,z⟩
    rw [executes_append]
    exact ⟨t,(executes_append step _ _ _ _).mpr ⟨t,r,run⟩,(clocks t i).2.1⟩
  · dsimp only [p]
    rw [charge_append,charge_append,charge_append,charge_append,(clocks t i).1,
      FieldLap130.cost,Finset.union_empty,Finset.union_empty]
    exact Finset.union_subset (Finset.union_subset a k) (resetRun (atTime i t)).2

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (w : W)
    (run : Executes step w (settledResponse m) (settledResponse m))
    (k : charge w ⊆ keys) (i : Bool) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (focused m i) ∧
    InClass C gTwo (src m) ⟨gTwo,dispatch w i⟩ ∧
    history C hr (src m) (dispatch w i) (ready (focused m i)) keys 3 :=
  closeRun C hc hr m i _ (common m w i run k).1 (common m w i run k).2

theorem bare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    InClass C gTwo (src m) ⟨gTwo,dispatch (.nil gTwo) i⟩ ∧
    history C hr (src m) (dispatch (.nil gTwo) i) (ready (focused m i)) keys 3 :=
  (named C hc hr m (.nil gTwo) rfl (Finset.empty_subset _) i).2.2.2.2

end Seeker.Feed260
