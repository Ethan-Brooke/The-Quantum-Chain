/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_the_receiver_statements_for_centre_charge_and_field_readings
title: Receiver in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Receiver155.lean and its original source and build records.
statement: The source setting, actual endpoints, original task and accounts from 154 are shared with the finite transport calculation on the original flight field.
-/
import Definitions.Def_APFSeeker_TheReceiverForCentreChargeAndFieldReadings

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Signal152 (before)

open Seeker.Route153 (arrival)

open Seeker.Trial153 (toReceiver)

open Seeker.Receiver153 (listen)

open Seeker.TwoHomes145 (remote extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.FieldLap130 (afterLap)

open Seeker.Frame154 (present TrialFacts)

open Seeker.Current155 (incoming integrated wordTicks)

open APFPaper6.TwoWays (jweight)

namespace Seeker.Receiver155

/-- These two weights enter from the two neighboring sites on the final
second-way tick. The receiver is at (remote,remote) in pair-position space. -/
theorem lastInputs (n : Fin 4) (k : Bool) :
    incoming (false,0) (beforeLast k (before n k)) remote remote =
      if k then (0,0) else (256,256) := by
  have gather : ∀ (s : Room), incoming (false,0) (beforeLast k s) remote remote =
      halves ((arrival k s).1.2 remote remote) := fun _ => rfl
  rw [gather]
  cases k with
  | false => rw [Route153.bright _ (FarSignal152.launchGrid n false)]; decide
  | true => rw [Route153.dark _ (FarSignal152.launchGrid n true) remote]; decide

theorem weightInFrame (gs : Frame154.Choices) (s : Room) (p q : V3) :
    jweight ((present gs s).1.1.2 p q) = jweight (s.1.2 p q) := by
  induction gs with
  | nil => rfl
  | cons wg rest ih =>
    exact (every_turn_made_place_by_place_keeps_the_weight wg.1 wg.2 _ p q).trans ih

theorem linksAtCuts (gs : Frame154.Choices) (x y : Room) :
    (present gs x).1.2 = (present gs y).1.2 := by
  induction gs with
  | nil => rfl
  | cons wg rest ih => exact congrArg (turnLinksOf wg.1 wg.2) ih

/-- An electric reading extracted entirely from the two link tables cannot give
opposite answers even at the actual, differently scheduled arrivals. -/
theorem noLinkDetector (gs : Frame154.Choices) (n : Fin 4) :
    ¬ ∃ read : (LinksQ × LinksQ) → Prop, ∀ k : Bool,
      read (present gs (arrival k (before n k))).1.2 ↔
        runs (APFOne.TurnWriter.writer remote) (arrival k (before n k)) := by
  rintro ⟨read,h⟩
  have yes := (h false).2 ((Route153.writerIff _ _ (FarSignal152.launchGrid n false)).2 rfl)
  rw [linksAtCuts gs _ (arrival true (before n true))] at yes
  exact Bool.noConfusion ((Route153.writerIff _ _ (FarSignal152.launchGrid n true)).1 ((h true).1 yes))

/-- The source setting, actual endpoints, original task and accounts from 154
are shared with the finite transport calculation on the original flight field. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4, ∀ gs : Frame154.Choices,
      (∀ t, TrialFacts C hr gs b (toReceiver n t t) (arrival t (before n t)) keys 3 {site}) ∧
      (∀ t, let s := before n t
            let I := integrated (wordTicks t) s.1.2 remote remote
            I = (if t then 0 else 512) ∧
            I = jweight ((present gs (arrival t s)).1.1.2 remote remote) ∧
            (runs (APFOne.TurnWriter.writer remote) (arrival t s) ↔ I ≠ 0)) ∧
      TrialFacts C hr gs b ((toReceiver n false false).append listen) (remoteEnd (before n false))
        (insert extra keys) 4 {site,remote} ∧
      ¬ InClassQO C gTwo (present gs (Trial150.launch b)) ⟨gTwo,(toReceiver n true true).append listen⟩ := by
  obtain ⟨orig,occ,service,n,h⟩ := Frame154.named C hc hr b
  refine ⟨orig,occ,service,n,fun gs => ⟨(h gs).2.1,?_,(h gs).2.2⟩⟩
  intro t
  have d := Current155.delivered n t
  refine ⟨d.1,?_,d.2⟩
  rw [weightInFrame]
  have bal := Current155.finiteBalance (wordTicks t) (before n t).1.2 remote remote
  rw [Current155.flightField,Current155.emptyArrivalSite] at bal
  simpa only [show jweight TwoWaysGrid.zeroJ = 0 from rfl,mul_zero,zero_add] using bal.symm

end Seeker.Receiver155
