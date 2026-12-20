/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_two_cut_difference_agrees_with_the_four_numbers_consumed_by_the_landed_joint
title: Each numerical corner of the landed Gaussian pairing is the difference of a first row before and after the two turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: Each numerical corner of the landed Gaussian pairing is the difference of a first row before and after the two turns. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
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

theorem folded (x y : GaussianInt) : fromCuts x y = x * y := by
  rw [fromCuts,(paired _).1]
  ext <;> simp [productReading,pairM,sub_eq_add_neg]

theorem oneRule (x y u : GaussianInt) :
    fromCuts (x+y) u = fromCuts x u + fromCuts y u ∧
    fromCuts u (x+y) = fromCuts u x + fromCuts u y ∧
    fromCuts (x + ⟨0,1⟩ * y) u = fromCuts x u + ⟨0,1⟩ * fromCuts y u ∧
    fromCuts u (x + ⟨0,1⟩ * y) = fromCuts u x + ⟨0,1⟩ * fromCuts u y := by
  simp only [folded]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem exactly (p q : APFTwoG.NumG) :
    let J := APFTwoG.TwoWays.pairOf p q
    J.1.first = fromCuts p.first q.first ∧
    J.1.second = fromCuts p.first q.second ∧
    J.2.first = fromCuts p.second q.first ∧
    J.2.second = fromCuts p.second q.second := by
  intro J
  simp only [folded]
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;>
    simp [J,APFTwoG.TwoWays.pairOf,APFTwoG.TwoWays.cmul,APFTwoG.NumG.first,
      APFTwoG.NumG.second,sub_eq_add_neg]

end Seeker.Read246
