/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_receiver_statements_for_oriented_square_readings
title: Receiver in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Receiver143.lean and its original source and build records.
statement: Same-trial physical comparison of two signed plane squares. It covers all anchored planar patterns matching the local twelve cells, without any condition on the remainder of the pattern. The side offer is a parameter of the word.
-/
import Theorems.Thm_APFSeeker_the_reference_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_word_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Receiver143

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Pair083 (named83)

open TrialField140 (liftRoom)

open Trial142 (served)

open PlanarTrial142 (pickAddr pickKey Flux)

/-- Same-trial physical comparison of two signed plane squares. It covers all
anchored planar patterns matching the local twelve cells, without any condition
on the remainder of the pattern. The side offer is a parameter of the word. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : Flux) (target reference side : Bool) (localData : Reference143.Matches A target reference) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let s := liftRoom L (served k)
    let w := Word143.full k side
    let y := Word143.terminal s side
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x s ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (Word143.throughPickup k) x (Word143.picked s) ∧
    charge (Word143.throughPickup k) = insert pickAddr Dispatch.keys ∧
    (InClassQO C gTwo x ⟨gTwo,Word143.throughPickup k⟩ ↔ 4 ≤ cap C gTwo) ∧
    Executes stepQO (Word143.toCut k) x (Word143.cut s) ∧
    charge (Word143.toCut k) = insert pickAddr Dispatch.keys ∧
    (∀ out, Executes stepQO w x out ↔ side = (target ^^ reference) ∧ out = y) ∧
    charge w = Word143.paid side ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ side = (target ^^ reference) ∧ 5 ≤ cap C gTwo) ∧
    (side = (target ^^ reference) → Return.satisfies C hr (y.1.1,y.2) ∧
      y.1.1.1 pickKey = true ∧ y.1.1.1 (Word143.key side) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
        (∃ z, Executes stepQO u y z) ∧ calibration gTwo (Word143.paid side ∪ charge u) ≤ cap C gTwo) := by
  intro L x s w y
  obtain ⟨original,run,member,midRun,midKeys,midPrice,arrival,arrivalKeys,
    complete,paid,bill,admission,rest⟩ := Word143.named C hc hr b k L side
  have guard : Word143.test s side ↔ side = (target ^^ reference) :=
    Reference143.guard A target reference side k localData
  exact ⟨original,run,member,midRun,midKeys,midPrice,arrival,arrivalKeys,
    fun out => (complete out).trans (and_congr_left fun _ => guard),paid,bill,
    admission.trans (and_congr_left fun _ => guard),fun eq => rest (guard.mpr eq)⟩

end Seeker.Receiver143
