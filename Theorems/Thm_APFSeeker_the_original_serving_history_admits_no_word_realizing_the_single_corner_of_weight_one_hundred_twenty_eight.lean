/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_serving_history_admits_no_word_realizing_the_single_corner_of_weight_one_hundred_twenty_eight
title: No finite original continuation of the serving history realizes the selected 128-weight K4 corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on combined admission, Paper 5 Supplement v7.33 on the composite, and the original Seeker 124 trial supplying the actual R4 input.
status: Original named serving histories in the supplied flat world, all original typed suffixes and effective budgets.
statement: The established first writer and served finish supply the integer-axis constraint. On the literal localized four-address response, R4 predicts 128 on its selected corner. Every executing native continuation gives an integer square on every corner. The original task and all spent keys remain in the positive service and admission statements.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_selected_original_corner_after_a_graded_word_has_integer_square_weight
import Theorems.Thm_APFSeeker_the_original_writer_and_service_finish_supply_the_corner_axes

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Radius102 (probeKey test)
open Seeker.Corner126 (score)

namespace Seeker.Trial126

theorem named126 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let J : TwoWays.Joint2 := (⟨4,0,0,0⟩,⟨0,4,0,0⟩)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    charge sameWord.val.2 = keys ∧ (∀ ε, bill86 ε sameWord.val.2 = 3*ε) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,sameWord.val.2.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h) (z : St h), Executes step (sameWord.val.2.append u) x z →
      ∀ p q a d, (∃ n : ℤ, score (z.1.2 p q) a d = n^2) ∧
      TwoWays.jweight (TwoWays.gainSecond d (TwoWays.gainFirst a (z.1.2 p q))) ≠ 128) ∧
    ∃ (q : V3) (z : Room),
      let k := probeKey .first q
      let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
      let v := Action123.next z
      let takeSide := TubeJoint.ctxSideAt q 2
      Executes step (test .first q) (finish b .onward y) z ∧ Executes step four x v ∧
      Record119.bit q v = true ∧ satisfies C hr v ∧ v.1.2 = TwoWaysGrid.onlyAtJ site q J ∧
      charge four = insert k keys ∧ (∀ ε, bill86 ε four = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,four⟩ ↔ 4 ≤ cap C gTwo) ∧
      TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site q 0 2 (v.1.2 site q) = 128 ∧
      (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,four.append u⟩ ↔
        (∃ t, Executes step u v t) ∧ calibration gTwo (insert k keys ∪ charge u) ≤ cap C gTwo) ∧
      ¬ (∃ (u : Word Fr gTwo gTwo) (t : Room),
        Executes step (four.append u) x t ∧ InClass C gTwo x ⟨gTwo,four.append u⟩ ∧
        satisfies C hr t ∧ (score (t.1.2 site q) true takeSide : ℝ) =
        TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site q 0 2 (v.1.2 site q)) := by
  intro x y J
  obtain ⟨owner,member,ad,ran,full,_,q,z,made,used,on,served,grid,price,fee,fit,_⟩ :=
    Pair124.named124 C hc hr side b m
  let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
  let v := Action123.next z
  have three : charge sameWord.val.2 = keys := Coupling.cost.2.1
  have tube : TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site q 0 2 (v.1.2 site q) = 128 := by
    rw [show v.1.2 = TwoWaysGrid.onlyAtJ site q J from grid,TwoWaysGrid.onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact Corner126.tubeWeight site q
  have grade : Phase126.Valid (Phase126.height site + Phase126.height q) v.1.2 := by
    rw [show v.1.2 = TwoWaysGrid.onlyAtJ site q J from grid]
    exact Seeds126.four site q
  refine ⟨owner,member,ad,ran,full,three,?_,?_,?_,q,z,made,used,on,served,grid,price,fee,fit,tube,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge sameWord.val.2) = 3*ε
    rw [show calibration gTwo (charge sameWord.val.2) = 3 from Coupling.cost.2.2,mul_comm]
  · intro h u
    rw [← three]
    exact Close124.fitsAfter C sameWord.val.2 ran u
  · intro h u t whole p r a d
    exact Weights126.afterPrefix sameWord.val.2 ran (Seeds126.flat m) u whole p r a d
  · intro h u
    simpa only [show charge four = insert (probeKey .first q) keys from price] using
      Close124.fitsAfter C four used u
  · rintro ⟨u,t,whole,_,_,eq⟩
    rw [tube] at eq
    have obs := (Weights126.afterPrefix four used grade u whole site q true (TubeJoint.ctxSideAt q 2)).2
    rw [Corner126.projected] at obs
    apply obs
    exact_mod_cast eq

end Seeker.Trial126
