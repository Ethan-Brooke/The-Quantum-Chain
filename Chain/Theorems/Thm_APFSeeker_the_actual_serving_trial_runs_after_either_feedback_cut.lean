/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_actual_serving_trial_runs_after_either_feedback_cut
title: Both prewrite insertions lead to the identical old focus and original full service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: Both prewrite insertions lead to the identical old focus and original full service. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_fixed_feedback_paths_leave_the_prewrite_grid_and_book_intact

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

theorem restoredFocus (late i : Bool) (m : Memory) :
    Executes step (before late i) (src m) (focused m i) ∧
    charge (before late i) ⊆ keys := by
  let t := endRoom (probe late (atTime i (src m)))
  obtain ⟨e,k,g⟩ := feedbackRun (src m) late i
  have exc : Executes step reset t (cleared m i) := by
    have a : (t.1,named83) = cleared m i := congrArg (fun z => (z,named83)) g
    exact a ▸ (resetRun t).1
  constructor
  · rw [before,executes_append]
    exact ⟨cleared m i,(executes_append step _ _ _ _).mpr ⟨t,e,exc⟩,FieldLap130.run false _⟩
  · rw [before,charge_append,charge_append,FieldLap130.cost,Finset.union_empty]
    exact Finset.union_subset k (resetRun t).2

theorem closeRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool)
    (w : W) (e : Executes step w (src m) (focused m i)) (k : charge w ⊆ keys) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (focused m i) ∧
    InClass C gTwo (src m) ⟨gTwo,w.append Coupling.trial⟩ ∧
    history C hr (src m) (w.append Coupling.trial) (ready (focused m i)) keys 3 := by
  have orig := Arrival255.original C hc hr m i
  have srv := (Write259.reached C hc hr m i).1
  have tail := srv.2.1
  have r : Executes step (w.append Coupling.trial) (src m) (ready (focused m i)) :=
    (executes_append step _ _ _ _).mpr ⟨_,e,tail.1⟩
  have paid : charge (w.append Coupling.trial) = keys := by
    rw [charge_append,tail.2.2.1]
    exact Finset.union_eq_right.mpr k
  have p := Relative225.price C _ _ _ r keys paid 3 Fork240.basic
  exact ⟨orig.1,orig.2.1,orig.2.2.1,srv,p.2.1.mpr (Fork240.capacity C hc),r,tail.2.1,paid,p⟩

theorem bothRuns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (late i : Bool) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (focused m i) ∧
    InClass C gTwo (src m) ⟨gTwo,whole late i⟩ ∧
    history C hr (src m) (whole late i) (ready (focused m i)) keys 3 :=
  closeRun C hc hr m i _ (restoredFocus late i m).1 (restoredFocus late i m).2

end Seeker.Feed260
