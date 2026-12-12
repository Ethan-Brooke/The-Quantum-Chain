/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_sixteen_tube_form_weights_on_the_original_written_packet
title: The sixteen two-place tube-form weights on the original written packet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, the original received field and the two-place R4 weight identity at the origin.
status: Mathematical predictions on the actual initialized packet under the supplied tube form.
statement: The first-way factors of the weights are 16, 16, 256 and 0. The second-way factors are 1, 0, 8 and 4. Their products are the sixteen tube-form weights on the original written packet.
note: The table does not install all tube-form context words on the original receiver. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_frontier_packet_supplies_the_direct_two_place_corner_weights
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.TwoPlaces APFOne.WithTheLink APFSib.Place Matrix Complex
open Seeker.Dispatch (Room)
open Seeker.Contact (Memory)
open Seeker.Derivation (flatFinish)
open Seeker.Reuse116 (finish depth)
open Seeker.Radius102 (test elapsed)

namespace Seeker.Table124

private theorem factor (c d : Fin 4) :
    cornerVal (toC (⟨4,0,0,0⟩,⟨0,4,0,0⟩)) c d =
      (ctxMat c (ix (ctxSide c)) 0 * ⟨4,0⟩ + ctxMat c (ix (ctxSide c)) 1 * ⟨0,4⟩) *
      ctxMat d (ix (ctxSide d)) 0 := by
  rw [cornerVal_eq]
  have zeroPair : (⟨0,0⟩ : ℂ) = 0 := rfl
  simp [Fin.sum_univ_two,toC,cpart,zeroPair]
  ring

private theorem firstFactor (c : Fin 4) :
    Complex.normSq (ctxMat c (ix (ctxSide c)) 0 * ⟨4,0⟩ + ctxMat c (ix (ctxSide c)) 1 * ⟨0,4⟩) =
      (![16,16,256,0] : Fin 4 → ℝ) c := by
  fin_cases c <;> norm_num [ctxMat,ctxSide,ix,Fmat,Pmat,Matrix.one_apply,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

private theorem secondFactor (d : Fin 4) :
    Complex.normSq (ctxMat d (ix (ctxSide d)) 0) = (![1,0,8,4] : Fin 4 → ℝ) d := by
  fin_cases d <;> norm_num [ctxMat,ctxSide,ix,Fmat,Pmat,Matrix.one_apply,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem onPacket (p q : V3) (c d : Fin 4) :
    jointWeightAt2 TubeForm.tubeFormLinks p q c d (⟨4,0,0,0⟩,⟨0,4,0,0⟩) =
      (![16,16,256,0] : Fin 4 → ℝ) c * (![1,0,8,4] : Fin 4 → ℝ) d := by
  rw [under_the_tube_form_at_every_two_places_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin,
    the_joints_record_weight_is_a_corner_after_the_two_words_matrices,factor,Complex.normSq_mul,
    firstFactor,secondFactor]

theorem onOriginalWrite (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ Lineage092.served92 C hr base) (b : Bool) (q : V3)
    (high : Coupling.height q = elapsed (depth b .onward) .first) {z : Room}
    (made : Executes step (test .first q) (finish b .onward (flatFinish m)) z) (c d : Fin 4) :
    jointWeightAt2 TubeForm.tubeFormLinks site q c d (z.1.2 site q) =
      (![16,16,256,0] : Fin 4 → ℝ) c * (![1,0,8,4] : Fin 4 → ℝ) d := by
  rw [(Corners124.prepared C hr base m hy b q high made).2,
    TwoWaysGrid.onlyAtJ,if_pos ⟨rfl,rfl⟩,onPacket]

end Seeker.Table124
