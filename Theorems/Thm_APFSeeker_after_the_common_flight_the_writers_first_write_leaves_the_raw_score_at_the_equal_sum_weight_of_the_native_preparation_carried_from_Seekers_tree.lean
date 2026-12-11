/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 341, 2026-12-02; not gated, not reviewed)
name: APFSeeker_after_the_common_flight_the_writers_first_write_leaves_the_raw_score_at_the_equal_sum_weight_of_the_native_preparation_carried_from_Seekers_tree
title: After the common flight, the writer's first write leaves the raw score at the equal-sum weight of the native
 preparation: Seeker's theorems, carried from Seeker's tree into the ledger's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 13:15 Pacific: "go on L8 - we will eventually derive the call on 2".
 Sib's links page, version 5, L8. Seeker's modules CoherentCarrier, RelativeStageCheck, NativePreparation,
 IndependentPackets and RawWriteScore, as built here. The definitions file of this pass.
status: PROVED, from the files named. Each theorem is Seeker's, carried with its statement and proof unchanged but
 for the renaming of namespaces APFOne.X to APFOne.Seeker.X, and one simp lemma (Complex.star_def) dropped from the
 private helper denominator, where with this file's imports it goes unused. Five of Seeker's helpers stay private.
statement: in words.
 1. (IndependentInlet.transport) The packet leaves the site empty, and after the flight the site holds the landed
    joint.
 2. (Sib263Comparison.held_values, equal_sum_on_the_two_controls) The two controls read as Held2, and their
    equal-sum weights are 1 and 1/2.
 3. (SibCoherentCarrier.carrier_on_the_original, carrier_weight_four, equal_sum_on_every_input, responses) The
    carrier of a state of gTwo is the two held components on the first two corners, of weight 4; the equal-sum
    projector's share on it is equalSumWeight of the held reading; on the controls, 1 and 1/2.
 4. (NativePreparation.carrier_density, equalSum_from_corners, original_response, native_responses) The native
    preparation's density on the corners, its equal-sum weight from the corners, that weight as the projector's
    share on the carrier, and on the two controls 1 and 1/2.
 5. (IndependentInlet.local_response) After the flight, the fraction at the site is the equal-sum weight of the
    native preparation.
 6. (RawWriteScore.incident_weight, after_actual_writer) The incident weight at the site is 16; and after the
    writer's first write following the flight, the raw score is the equal-sum weight of the native preparation.
note: The embedding, the packet, the flight and the score are Seeker's choices, carried and not derived. Nothing
 here says a score or a weight is a probability. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree

set_option autoImplicit false

namespace APFOne.Seeker.IndependentInlet

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter APFOne.Seeker.RelativeRecombination
open APFOne.Seeker.TicksBeforePair (site low high)

private theorem adds (n m : Num4) :
    MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 (rowPackets n m))) site = nadd n m := by
  cases n; cases m
  apply Num4.ext <;>
    norm_num [nadd,MarkGrid.tickField,MarkWorld.relay,rowPackets,MarkGrid.behind,MarkGrid.ahead,
      site,low,high,lowB,highB,V3.mk.injEq]
  all_goals ring

theorem transport (a b : Amp) :
    emit a b site site = zeroJ ∧ LoadedInlet.fly (emit a b) site site = landed a b := by
  constructor
  · simp [emit,rowPackets,zeroJ,low,high,lowB,highB,site]
  · change (MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (emit a b site q).1))) site,
      MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (emit a b site q).2))) site) = _
    simp only [emit,if_true,adds,landed,TwoWays.jadd]

end APFOne.Seeker.IndependentInlet

namespace APFOne.Seeker.Sib263Comparison

open APFPaper1.Continuation APFMark.Inside LawsOfForm
open APFOne.Seeker.TurnWriter APFOne.Seeker.RelativeRecombination APFPaper5.K3
open APFOne.Seeker.TicksBeforePair (site)

theorem held_values :
    represented (signStart false) = (⟨1,1,1,1⟩ : Held2) ∧
    represented (signStart true) = (⟨1,1,-1,1⟩ : Held2) := ⟨rfl, rfl⟩

theorem equal_sum_on_the_two_controls :
    equalSumWeight (represented (signStart false)) = 1 ∧
    equalSumWeight (represented (signStart true)) = 1/2 := by
  rw [held_values.1, held_values.2]
  norm_num [equalSumWeight]

end APFOne.Seeker.Sib263Comparison

namespace APFOne.Seeker.SibCoherentCarrier

open APFPaper1.Continuation APFMark.Inside LawsOfForm APFOne.Seeker.TurnWriter
open APFOne.Seeker.RelativeRecombination APFPaper5.K3
open APFOne.Seeker.TicksBeforePair (site)
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.Place Matrix

private theorem cast_sign (b : Bool) : (signZ b : ℝ) = signOf b := by cases b <;> norm_num [signZ, signOf]

theorem carrier_on_the_original (x : St gTwo) :
    toC (joint x) = vector (represented x) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, joint, numOfTwo, vector, represented, twoAsHeld, cast_sign] <;> rfl

private theorem numerator (u : Ix → ℂ) :
    wform u (plus *ᵥ u) =
      (((u (0,0)).re + (u (0,1)).re)^2 + ((u (0,0)).im + (u (0,1)).im)^2)/2 := by
  norm_num [wform, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    plus, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply, Complex.star_def]
  ring

private theorem denominator (u : Ix → ℂ) :
    wform u u = ∑ i : Ix, ((u i).re ^ 2 + (u i).im ^ 2) := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, pow_two]

private theorem sign_sq (b : Bool) : (signOf b)^2 = 1 := by cases b <;> norm_num [signOf]

theorem carrier_weight_four (x : St gTwo) : wform (toC (joint x)) (toC (joint x)) = 4 := by
  rw [carrier_on_the_original,denominator]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,vector,represented,twoAsHeld,sign_sq]

theorem equal_sum_on_every_input (x : St gTwo) :
    stateAt (toC (joint x)) plus = Sib263Comparison.equalSumWeight (represented x) := by
  rw [stateAt,carrier_weight_four,numerator,carrier_on_the_original]
  simp [vector,Sib263Comparison.equalSumWeight]
  ring

theorem responses :
    stateAt (toC (joint (control false))) plus = 1 ∧
    stateAt (toC (joint (control true))) plus = 1/2 := by
  simp only [equal_sum_on_every_input]
  exact Sib263Comparison.equal_sum_on_the_two_controls

end APFOne.Seeker.SibCoherentCarrier

namespace APFOne.Seeker.NativePreparation

open APFMark.Inside
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TurnRule3 (weight)
open APFSib.JointBridge APFSib.JointFrag APFSib.Fragment
open APFPaper1.Continuation APFOne.Seeker.TurnWriter

theorem carrier_density (a b : APFMark.Inside.St modulator) (u v : Fin 2 × Fin 2) :
    rhoJ (ofModulators a b) (corners u) (corners v) =
      (1/4 : ℂ) * (APFSib.Place.toC (carrierJoint a b) u *
                    star (APFSib.Place.toC (carrierJoint a b) v)) := by
  unfold rhoJ ofModulators pureJoint
  rw [Fin.sum_univ_one]
  simp [carrier_weight, ketN, jvec]

theorem equalSum_from_corners (a b : APFMark.Inside.St modulator) :
    equalSum (ofModulators a b) =
      let j := carrierJoint a b
      let u := APFSib.Place.toC j (0,0)
      let v := APFSib.Place.toC j (0,1)
      Complex.normSq (u + v) / 8 := by
  unfold equalSum
  simp only [carrier_density]
  generalize APFSib.Place.toC (carrierJoint a b) (0,0) = u
  generalize APFSib.Place.toC (carrierJoint a b) (0,1) = v
  simp [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im]
  ring

theorem original_response (x : APFOne.St gTwo) :
    equalSum (original x) = APFSib.Place.stateAt (APFSib.Place.toC (SibCoherentCarrier.joint x))
      SibCoherentCarrier.plus := by
  rw [SibCoherentCarrier.equal_sum_on_every_input, original, equalSum_from_corners]
  change Complex.normSq (APFSib.Place.toC (SibCoherentCarrier.joint x) (0,0) +
                         APFSib.Place.toC (SibCoherentCarrier.joint x) (0,1)) / 8 = _
  rw [SibCoherentCarrier.carrier_on_the_original]
  simp [SibCoherentCarrier.vector, Sib263Comparison.equalSumWeight, Complex.normSq_apply]
  ring

theorem native_responses :
    equalSum (original (SibCoherentCarrier.control false)) = 1 ∧
    equalSum (original (SibCoherentCarrier.control true)) = 1/2 := by
  simp only [original_response]
  exact SibCoherentCarrier.responses

end APFOne.Seeker.NativePreparation

namespace APFOne.Seeker.IndependentInlet

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter APFOne.Seeker.RelativeRecombination
open APFOne.Seeker.TicksBeforePair (site low high)

theorem local_response (x : St gTwo) :
    fraction (LoadedInlet.fly (packet x) site site) = NativePreparation.equalSum (NativePreparation.original x) := by
  rw [NativePreparation.original_response,SibCoherentCarrier.equal_sum_on_every_input]
  unfold packet
  rw [(transport _ _).2]
  let a := RelativeRead.outs (firstOf x.2)
  let b := RelativeRead.outs (secondOf x.2)
  change fraction (landed (signZ a.1,signZ a.2) (signZ b.1,signZ b.2)) =
    ((signOf a.1+signOf b.1)^2+(signOf a.2+signOf b.2)^2)/8
  have allCases (u v : Bool × Bool) :
      fraction (landed (signZ u.1,signZ u.2) (signZ v.1,signZ v.2)) =
        ((signOf u.1+signOf v.1)^2+(signOf u.2+signOf v.2)^2)/8 := by
    rcases u with ⟨x,y⟩; rcases v with ⟨z,w⟩
    cases x <;> cases y <;> cases z <;> cases w <;>
      norm_num [fraction,APFSib.JointBridge.jweight,weight,gainPair,landed,TwoWays.jadd,nadd,
        fromFirst,fromSecond,signZ,signOf]
  exact allCases a b

end APFOne.Seeker.IndependentInlet

namespace APFOne.Seeker.RawWriteScore

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter
open APFOne.Seeker.TicksBeforePair (site)
open APFOne.Seeker.IndependentInlet APFSib.JointBridge

/-- The local incident grid norm is the same on all sixteen sign preparations. -/
theorem incident_weight (x : St gTwo) : jweight (LoadedInlet.fly (packet x) site site) = 16 := by
  unfold packet
  rw [(transport _ _).2]
  let a := RelativeRead.outs (firstOf x.2)
  let b := RelativeRead.outs (secondOf x.2)
  change jweight (landed (signZ a.1,signZ a.2) (signZ b.1,signZ b.2)) = 16
  have allCases (u v : Bool × Bool) :
      jweight (landed (signZ u.1,signZ u.2) (signZ v.1,signZ v.2)) = 16 := by
    rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [jweight,weight,landed,TwoWays.jadd,nadd,fromFirst,fromSecond,signZ]
  exact allCases a b

/-- On each successful opposed-pair first write after the common flight, the
raw output field itself contains the calibrated weight of the source. -/
theorem after_actual_writer (x y : St gTwo)
    (write : step gTwo gTwo (writer site) (LoadedInlet.blank x.2 (LoadedInlet.fly (packet x))) y) :
    score y = NativePreparation.equalSum (NativePreparation.original x) := by
  obtain ⟨_,rfl⟩ := write
  have h := local_response x
  unfold fraction at h
  rw [incident_weight] at h
  change (jweight (madePairF site false (LoadedInlet.fly (packet x)) site site) : ℝ) / 16 = _
  simpa only [madePairF, onlyAtJ, true_and, if_true, Int.cast_ofNat] using h

end APFOne.Seeker.RawWriteScore
