/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_same_row_addition_picks_out_exactly_one_of_the_two_calibrated_earlier_inputs
title: The held product agrees with the first way test on the chosen window and can disagree at the fixed cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The held product agrees with the first way test on the chosen window and can disagree at the fixed cut. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_way_row_sum_does_not_descend_even_after_the_scale_is_forgotten
import Theorems.Thm_APFSeeker_the_four_actual_arrays_recover_the_mark_product_and_the_second_turn_from_sign_coincidences

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

open APFTwoG.TwoWays (firstOpen jcmul)

theorem scaled (p : Joint2) (n : ℤ × ℤ) :
    toJ (CornerScalar.joint n p) = jcmul n.1 n.2 (toJ p) := rfl

theorem window (u z : Room) (h : stable u) (e : Executes step twiceHere u z)
    (i : Bool) (n : ℤ × ℤ) (small : n = (0,2) ∨ n = (0,-2))
    (eq : pairOf (native u.2) (native z.2) = CornerScalar.joint n (factors i i)) :
    let A := joint z.2
    let Y := joint (finish A (twice A) z).2
    let j := unpack A Y
    j = jcmul n.1 n.2 (toJ (factors i i)) ∧
    (firstOpen true (merge j) ↔ answer (factors i i)) ∧
    (A 0 0 = -1 ↔ i = true) := by
  intro A Y j
  have nz : n ≠ (0,0) := by rcases small with rfl|rfl <;> decide
  obtain ⟨t,k,hz,_⟩ := twoRun u h
  have same := (First224.separate _ e k).1 rfl
  have hy : Y = twice A := by
    have hs : stable z := by
      unfold stable
      rw [same]
      exact hz
    obtain ⟨_,_,_,_,v⟩ := Test231.cutJoint A z hs
    exact (Test231.interiors (twice A) (Test231.turned A z)).2.2.2.trans v
  have p : j = jcmul n.1 n.2 (toJ (factors i i)) := by
    unfold j
    rw [hy]
    exact (actualDecode u z h e).1.trans ((congrArg toJ eq).trans (scaled _ _))
  refine ⟨p,by rw [p,sumTest _ _ nz,answerIff],?_⟩
  obtain ⟨a,b⟩ := shown u z h e
  have key : ∀ (x y : D) (l : Bool),
      (pairRead x y = CornerScalar.joint (0,2) (factors l l) ∨
       pairRead x y = CornerScalar.joint (0,-2) (factors l l)) →
      (sheet x y 0 0 = -1 ↔ l = true) := by decide +kernel
  unfold A
  rw [a]
  exact key _ _ i (small.imp (fun h' => by rw [← b,eq,h']) (fun h' => by rw [← b,eq,h']))

end Seeker.Read246
