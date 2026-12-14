/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_device_statements_for_field_contributions_and_source_changes
title: Device in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Device158.lean and its original source and build records.
statement: Original B06 protocols are individual typed words. None can produce the two local receiver joint values on these original delivered inputs. Only the receiver component has to be reproduced here; endpoint contexts may differ from the arrival context.
-/
import Definitions.Def_APFSeeker_TheDeviceForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (loaded delivered)

open Seeker.Offer157 (arrival toReceiver)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Device158

theorem factor (n : Fin 4) (sender : Bool) :
    toReceiver n sender false false = (loaded n sender).append bypass := by
  simp only [toReceiver,Gate157.setup,Gate157.gated,bypass,Word.append_assoc]

/-- A positive-only native receiver can reproduce the registration predicate
from both source settings. The turned input is rejected by the source test
before flight, even though its correct matched arm reaches a full-task dark
arrival. Thus registration success alone cannot identify a two-arrival device. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      Complete C hr b (toReceiver n true true true) (arrival n true true) ∧
      (∀ z : Room, ¬ Executes step bypass (delivered n true) z) ∧
      FarSignal152.Receipt C hr b (((loaded n false).append bypass).append Receiver153.listen)
        (Relay157.finish (arrival n false false)) ∧
      ∀ sender : Bool, InClass C gTwo (launch b)
        ⟨gTwo,((loaded n sender).append bypass).append Receiver153.listen⟩ ↔
          sender = false ∧ 4 ≤ cap C gTwo := by
  obtain ⟨orig,n,opts⟩ := Gate157.named C hc hr b
  have ends (s : Bool) := Relay157.continued C hr b _ _ ((opts s s).2.2.2 rfl s)
  have receipt := Relay157.register C hr b _ _ (ends false) (Relay157.homeFresh n false).1
    (Relay157.ready n false)
  change FarSignal152.Receipt C hr b
    ((toReceiver n false false false).append Receiver153.listen) (Relay157.finish (arrival n false false)) at receipt
  rw [factor] at receipt
  have noGo (z : Room) : ¬ Executes step bypass (delivered n true) z := by
    intro run
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨_,read,_⟩ := (executes_append step _ _ _ _).mp pre
    exact Bool.noConfusion (((opts true false).2.2.1 _).mp read).1
  refine ⟨orig,n,ends true,noGo,receipt,?_⟩
  intro sender
  cases sender with
  | false => simpa only [true_and] using receipt.2.1
  | true =>
    constructor
    · rintro ⟨⟨_,run⟩,_⟩
      obtain ⟨z,first,_⟩ := (executes_append step _ _ _ _).mp run
      obtain ⟨s,load,bypassRun⟩ := (executes_append step _ _ _ _).mp first
      obtain rfl : s = delivered n true := Trial150.sameEnd load (opts true true).1.1
      exact (noGo z bypassRun).elim
    · rintro ⟨h,_⟩
      exact Bool.noConfusion h

/-- Original B06 protocols are individual typed words. None can produce the
two local receiver joint values on these original delivered inputs. Only the
receiver component has to be reproduced here; endpoint contexts may differ
from the arrival context. -/
theorem noOriginalProtocol (n : Fin 4) :
    ¬ ∃ p : Pr gTwo, ∃ x y : St p.val.1,
      Executes step p.val.2 (delivered n false) x ∧ Executes step p.val.2 (delivered n true) y ∧
      x.1.2 remote remote = (arrival n false false).1.2 remote remote ∧
      y.1.2 remote remote = (arrival n true true).1.2 remote remote := by
  rintro ⟨p,x,y,left,right,a,b⟩
  have same := Schedule157.sameField _ _
    ((Relay157.sourceField n false).trans (Relay157.sourceField n true).symm) rfl left right
  have atPort := a.symm.trans ((congrArg (fun F : APFPaper6.TwoWaysGrid.JField => F remote remote) same).trans b)
  rw [(Offer157.arrivalEntries n false).1,(Offer157.arrivalEntries n true).2] at atPort
  exact (by decide : (⟨0,0,0,256⟩,⟨0,-256,0,0⟩) ≠ APFPaper6.TwoWaysGrid.zeroJ) atPort

end Seeker.Device158
