/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_two_place_reading_applies_to_the_prepared_and_served_joints_with_distinct_results
title: The two-place reading takes the prepared or served home joint, and these cuts give distinct results
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the original serving trial and the supplied two-place theorem.
status: Two named original launches at one home under the supplied tube form.
statement: The original serving trial provides the home record of the prepared joint's context. Evaluating that context afresh on the served joint has a different weight. The bundled comparison of all sixteen settings accepts the projected nonzero served joint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Match128
open APFOne.TwoPlaces APFOne.TubeForm APFSib.Place

namespace Seeker.Consumer129

local notation "W" => jointWeightAt2 tubeFormLinks site site

/-- The finished joint is a fresh input to the same context calculation. -/
theorem again (b : Bool) (m : Contact.Memory) :
    W 0 2 ((finished b m).1.2 site site) = 1024 := by
  rw [jointWeightAt2, Corner126.complexReading, finishedField128, TwoWaysGrid.onlyAtJ, if_pos ⟨rfl,rfl⟩]
  cases b <;> norm_cast

/-- The two prepared trials already separate at another two-place setting. -/
theorem exchanged (b : Bool) (m : Contact.Memory) :
    W 2 0 ((prepared b m).1.2 site site) = if b then 0 else 256 := by
  rw [jointWeightAt2, Corner126.complexReading, preparedHome128]
  cases b <;> norm_cast

theorem baseSum (b : Bool) (m : Contact.Memory) :
    let J := (prepared b m).1.2 site site
    W 0 0 J + W 0 1 J + W 1 0 J + W 1 1 J = 32 := by
  dsimp only
  simp only [jointWeightAt2, Corner126.complexReading, preparedHome128]
  cases b <;> norm_cast

theorem servedNonzero (b : Bool) (m : Contact.Memory) :
    toC ((finished b m).1.2 site site) ≠ 0 := by
  rw [finishedField128, TwoWaysGrid.onlyAtJ, if_pos ⟨rfl,rfl⟩]
  intro h
  have e := congrArg (fun v : Ix → ℂ => (v (0,1)).im) h
  cases b <;> norm_num [toC,cpart] at e

theorem preparedNonzero (b : Bool) (m : Contact.Memory) :
    toC ((prepared b m).1.2 site site) ≠ 0 := by
  rw [preparedHome128]
  intro h
  have e := congrArg (fun v : Ix → ℂ => (v (0,0)).re) h
  cases b <;> norm_num [toC,cpart] at e

/-- The actual prepared joints give the same selected weight, with distinct projective states. -/
theorem singleEntry (m : Contact.Memory) :
    let J := (prepared false m).1.2 site site
    let K := (prepared true m).1.2 site site
    W 0 2 J = W 0 2 K ∧ ¬ ∃ κ : ℂ, toC K = κ • toC J := by
  intro J K
  constructor
  · rw [show W 0 2 J = _ from Tube128.sameInputReading false m,
      show W 0 2 K = _ from Tube128.sameInputReading true m,
      homeScore128, homeScore128]
  · intro rel
    have all := ((under_the_tube_form_at_every_two_places_k2s_clause_7a_and_k4_and_k5_for_the_joint
      site site).2.1 J K (preparedNonzero false m) (preparedNonzero true m)).mpr rel 2 0
    change W 2 0 J * (W 0 0 K + W 0 1 K + W 1 0 K + W 1 1 K) =
      W 2 0 K * (W 0 0 J + W 0 1 J + W 1 0 J + W 1 1 J) at all
    dsimp only [J, K] at all
    rw [exchanged, exchanged, baseSum, baseSum] at all
    norm_num at all

/-- Clause 7a, instantiated at the reached field cut with its nonzero premise discharged. -/
theorem reconstruction (b : Bool) (m : Contact.Memory) (K : TwoWays.Joint2) (hK : toC K ≠ 0) :
    let J := (finished b m).1.2 site site
    ((∀ c d, W c d J * (W 0 0 K + W 0 1 K + W 1 0 K + W 1 1 K) =
        W c d K * (W 0 0 J + W 0 1 J + W 1 0 J + W 1 1 J)) ↔
      ∃ κ : ℂ, toC K = κ • toC J) :=
  (under_the_tube_form_at_every_two_places_k2s_clause_7a_and_k4_and_k5_for_the_joint site site).2.1
    _ K (servedNonzero b m) hK

/-- Native execution and the specific entry of the bundled single-link comparison on the original trial. -/
theorem named129 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := prepared b named83
    let c := atPair b named83
    let v := written b named83
    let z := finished b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    WriterBoundary.ServesAt C hr c v ∧ satisfies C hr z ∧ Executes step word x z ∧
    charge sameWord.val.2 = keys ∧ charge word = insert key keys ∧
    (∀ ε, Price086.bill86 ε word = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,word⟩ ↔ 4 ≤ cap C gTwo) ∧
    cls C v ≠ (alignTwo C hr site).carrier ∧
    WithTheLink.jointRecordWeight (Quarter.witnessLinks 1) 0 2 (y.1.2 site site) =
      (Corner126.score (z.1.2 site site) true (TubeJoint.ctxSideAt site 2) : ℝ) ∧
    W 0 2 (y.1.2 site site) = 128 ∧ W 0 2 (z.1.2 site site) = 1024 ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,word.append u⟩ ↔
      (∃ s, Executes step u z s) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y c v z
  obtain ⟨owner,member,pre,serve,ad,_,_,_,_,all,task,whole,three,_,four,fee,fit,_,_,weight,_,diff,future⟩ :=
    Trial128.named128 C hc hr b
  have single := (under_the_tube_form_at_every_two_places_k2s_clause_7a_and_k4_and_k5_for_the_joint
    site site).1 0 2 (y.1.2 site site)
  exact ⟨owner,member,pre,serve,ad,all,task,whole,three,four,fee,fit,diff,
    single.symm.trans (Tube128.sameInputReading b named83),weight,again b named83,future⟩

end Seeker.Consumer129
