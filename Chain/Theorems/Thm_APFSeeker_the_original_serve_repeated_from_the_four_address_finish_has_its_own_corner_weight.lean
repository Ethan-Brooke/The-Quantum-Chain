/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_serve_repeated_from_the_four_address_finish_has_its_own_corner_weight
title: Repeating the original serving word from the reached four-address finish gives a different selected weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word service and cost, Paper 5 Supplement v7.33 on composite readings, the exact original served field of 128 and the original writer and keeper.
status: A specified second use on both named original launches in the supplied world.
statement: The same serving word executes again from the actual reached finish, serves the entire family and reuses the spent addresses. Its selected corner has weight 2048 on this second service.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_place_reading_applies_to_the_prepared_and_served_joints_with_distinct_results

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (tickSecond gainPair onlyAtJ zeroJ)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord)
open Seeker.Dispatch (keys)
open Seeker.Match128
open Seeker.Return (satisfies)

namespace Seeker.Second129

theorem returnHome (b : Bool) :
    (six (finished b named83)).1.2 site site =
      if b then (⟨0,0,-32,32⟩,⟨32,32,0,0⟩) else (⟨0,0,-32,-32⟩,⟨32,-32,0,0⟩) := by
  change tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (tickSecond 1 (finished b named83).1.2))))) site site = _
  rw [finishedField128]
  cases b <;> decide +kernel

theorem servedAgain (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let z := finished b named83
    let c := six z
    let tail := ServingMotion.finish (act (writer site) c)
    let w := word.append sameWord.val.2
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step word x z ∧ satisfies C hr z ∧ Executes step sameWord.val.2 z tail ∧
    InClass C gTwo z sameWord.val ∧ WriterBoundary.ServesAt C hr c (act (writer site) c) ∧
    Executes step w x tail ∧ satisfies C hr tail ∧
    TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site site 0 2 (z.1.2 site site) = 1024 ∧
    Corner126.score (tail.1.2 site site) true (TubeJoint.ctxSideAt site 2) = 2048 ∧
    charge w = insert key keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ y, Executes step u tail y) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x z c tail w
  obtain ⟨owner,mem,_,_,_,_,full,ran,three,_,_,_,_⟩ :=
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)
  have live : runs (writer site) c := by
    change gainPair false ((six (finished b named83)).1.2 site site) ≠ zeroJ
    rw [returnHome]
    cases b <;> decide
  have service := (FullLinkedService.service_iff C hc hr c).2 live
  have next : Executes step sameWord.val.2 z tail :=
    (executes_append step Coupling.motion (writeServe site) _ _).2 ⟨_,Run128.sixRun z,service.2.2.1⟩
  have nextFits : InClass C gTwo z sameWord.val := by
    refine ⟨⟨tail,next⟩,?_⟩
    change calibration gTwo (charge Coupling.trial) ≤ _
    rw [Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have both : Executes step w x tail :=
    (executes_append step word sameWord.val.2 _ _).2 ⟨z,ran,next⟩
  have paid : charge w = insert key keys := by
    rw [show w = word.append sameWord.val.2 from rfl,charge_append,Run128.chargeAll,three]
    exact Finset.union_eq_left.mpr (Finset.subset_insert _ _)
  have size : calibration gTwo (charge w) = 4 := by
    simpa only [paid,Run128.chargeAll] using Run128.sizeAll
  refine ⟨owner,mem,ran,full,next,nextFits,service,both,service.2.2.2.2.2.1,
    Consumer129.again b named83,?_,paid,?_,?_,?_⟩
  · change Corner126.score ((onlyAtJ site site (gainPair false ((six (finished b named83)).1.2 site site))) site site) true _ = 2048
    rw [returnHome,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    cases b <;> decide
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ y, Executes step w x y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,both⟩
  · intro j u
    rw [← paid]
    exact Close124.fitsAfter C w both u

end Seeker.Second129
