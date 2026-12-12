/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses
title: One separated making before the original served trial retains the signed K4 corner at weight 128
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original finite word execution, Paper 5 Supplement v7.33, the two-place tube setting, the fresh separated record and the native opposed writer.
status: Either supplied original launch side on the named occupant's memory. One specified home setting.
statement: The field of this prepared trial gives the same selected complex amplitude through the tube and the original native receiver. Its pair writer and keeper serve the original entire task. Four addresses suffice and the next procedure is charged on the union of keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_prepared_full_field_and_its_home_joint_return_the_same_corner_through_the_tube
import Theorems.Thm_APFSeeker_the_separated_entry_is_readable_after_the_original_write_and_distinguishes_its_carrier

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Match128
open APFOne.TubeJoint (ctxSideAt)

namespace Seeker.Trial128

theorem named128 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := prepared b named83
    let c := atPair b named83
    let v := written b named83
    let z := finished b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    c.1.1 (pairKey site) = false ∧ step gTwo gTwo (writer site) c v ∧
    v.1.1 (pairKey site) = true ∧ z.1.1 entry = true ∧
    WriterBoundary.ServesAt C hr c v ∧ satisfies C hr z ∧
    Executes step word x z ∧ charge sameWord.val.2 = keys ∧
    key ∉ keys ∧ charge word = insert key keys ∧ (∀ ε, Price086.bill86 ε word = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,word⟩ ↔ 4 ≤ cap C gTwo) ∧
    (Corner126.coords (z.1.2 site site) true (ctxSideAt site 2) = ((if b then -8 else 8),-8)) ∧
    Corner126.score (z.1.2 site site) true (ctxSideAt site 2) = 128 ∧
    TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site site 0 2 (y.1.2 site site) = 128 ∧
    TubeJoint.runSecond TubeForm.tubeFormLinks (TubeJoint.wordsAt site 2) y.1.2 site site =
      c.1.2 site site ∧
    cls C v ≠ (alignTwo C hr site).carrier ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,word.append u⟩ ↔
      (∃ s, Executes step u z s) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y c v z
  obtain ⟨owner,member,pre,serve,ad,all,task,whole,three,four,fee,fit,future⟩ :=
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)
  obtain ⟨off,on,_,stored⟩ := Probe128.book b named83
  have weight := homeScore128 b named83
  have sizeOne : 1 ≤ cap C gTwo := by
    change 1 ≤ C + _
    exact le_trans hc (le_add_of_nonneg_right (by positivity))
  refine ⟨owner,member,pre,serve,ad,off,all.2.1,on,stored,all,task,whole,three,Run128.fresh,
    four,fee,fit,?_,weight,?_,Tube128.fullReturn b named83,
    Probe128.classDifferent C hr b named83 sizeOne,future⟩
  · change Corner126.coords ((finished b named83).1.2 site site) true _ = _
    rw [finishedField128,TwoWaysGrid.onlyAtJ,if_pos ⟨rfl,rfl⟩]
    cases b <;> rfl
  · rw [show TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site site 0 2 (y.1.2 site site) =
       (Corner126.score (z.1.2 site site) true (ctxSideAt site 2) : ℝ) from Tube128.sameInputReading b named83,
       show Corner126.score (z.1.2 site site) true (ctxSideAt site 2) = 128 from weight]
    norm_num

end Seeker.Trial128
