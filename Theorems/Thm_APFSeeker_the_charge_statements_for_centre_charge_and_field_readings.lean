/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_the_charge_statements_for_centre_charge_and_field_readings
title: Charge in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Charge155.lean and its original source and build records.
statement: The same settings at which the raw additive reading vanishes retain the physical task and the actual positive response of the original process.
-/
import Definitions.Def_APFSeeker_TheChargeForCentreChargeAndFieldReadings

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open Seeker.TwoHomes145 (remote)

open Seeker.Signal152 (before)

open Seeker.Route153 (arrival)

namespace Seeker.Charge155

theorem portValues (n : Fin 4) : port n false = opposed 16 ∧ port n true = opposed 0 := by
  constructor
  · exact Route153.bright _ (FarSignal152.launchGrid n false)
  · exact Route153.dark _ (FarSignal152.launchGrid n true) remote

/-- The half turn here is the actual action on the second way's two components. -/
theorem halfAtEight : APFSib.Links.jointPow 2 (opposed 8) = opposed (-8) := by decide

/-- Even just on this amplitude line, additivity and one native half-turn
    identification force a zero answer at the actual bright port. Fusion
    additivity of representation labels does not imply this amplitude premise. -/
theorem additiveBlind {A : Type*} [AddCommGroup A] (read : TwoWays.Joint2 → A)
    (add : ∀ j k : ℤ, read (opposed (j+k)) = read (opposed j) + read (opposed k))
    (turn : read (APFSib.Links.jointPow 2 (opposed 8)) = read (opposed 8)) (n : Fin 4) :
    read (port n false) = 0 ∧ read (port n true) = 0 := by
  rw [(portValues n).1, (portValues n).2]
  have base : read (opposed 0) = 0 := by
    apply add_left_cancel (a := read (opposed 0))
    rw [← add 0 0, add_zero, add_zero]
  refine ⟨?_,base⟩
  calc
    read (opposed 16) = read (opposed 8) + read (opposed 8) := add 8 8
    _ = read (opposed (-8)) + read (opposed 8) := by
      rw [← halfAtEight, turn]
    _ = read (opposed 0) := (add (-8) 8).symm
    _ = 0 := base

/-- The native component weights can discriminate these two trials. They
    are squared field readings, with a separate physical positive make guard. -/
theorem localWeight (n : Fin 4) :
    weight (port n false).1 + weight (port n false).2 = 512 ∧
    weight (port n true).1 + weight (port n true).2 = 0 := by
  rw [(portValues n).1, (portValues n).2]
  decide

/-- The same settings at which the raw additive reading vanishes retain the
    physical task and the actual positive response of the original process. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∃ n : Fin 4,
      (∀ t, Trial150.Complete C hr b (Trial153.toReceiver n t t) (arrival t (before n t))) ∧
      FarSignal152.Receipt C hr b ((Trial153.toReceiver n false false).append Receiver153.listen)
        (RemoteCut152.remoteEnd (before n false)) ∧
      ¬ InClass C gTwo (Trial150.launch b) ⟨gTwo,(Trial153.toReceiver n true true).append Receiver153.listen⟩ ∧
      (∀ t (m : Contact.Memory), runs (APFOne.TurnWriter.writer remote) ((arrival t (before n t)).1,m) ↔ t = false) ∧
      ∀ {A : Type} [AddCommGroup A] (read : TwoWays.Joint2 → A),
        (∀ j k : ℤ, read (opposed (j+k)) = read (opposed j) + read (opposed k)) →
        read (APFSib.Links.jointPow 2 (opposed 8)) = read (opposed 8) →
        read (port n false) = 0 ∧ read (port n true) = 0 := by
  obtain ⟨orig,_,_,n,_,prefixes,_,test,bright,dark⟩ := Trial153.named C hc hr b
  exact ⟨orig,n,prefixes,bright,dark,test,fun read add turn => additiveBlind read add turn n⟩

end Seeker.Charge155
