/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_one_reversal_on_the_actual_pair_forces_the_temporal_contrast_among_two_sample_linear_readings
title: A first reversal determines the coefficients of a two sample reading up to one calibration
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: A first reversal determines the coefficients of a two sample reading up to one calibration. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_change_of_one_raw_row_passes_the_three_tests_and_the_sum_fails_on_every_held_pair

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

theorem reverseIff (m : Memory) (a b : GaussianInt) :
    blend a b (twice (joint m)) = - blend a b (joint m) ↔ b = -a := by
  let X := joint m
  have inv : twice (twice X) = X := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [twice,knockFirst,knockSecond]
  have eq : blend a b (twice X) + blend a b X = (a+b) * together X := by
    change (a * line (twice X) + b * line (twice (twice X))) +
      (a * line X + b * line (twice X)) = (a+b) * (line X + line (twice X))
    rw [inv]
    ring
  change blend a b (twice X) = - blend a b X ↔ _
  rw [← add_eq_zero_iff_eq_neg,eq,mul_eq_zero,or_iff_left (nonzero m).2,add_comm,add_eq_zero_iff_eq_neg]

theorem onlyDifference (m : Memory) (a b : GaussianInt) :
    let A := joint m
    let B := twice A
    let third := knockSecond B
    passThree A B third (twice third) (blend a b) ↔ b = -a := by
  intro A B third
  constructor
  · intro h
    exact (reverseIff m a b).mp h.1
  rintro rfl
  have k (X : JointM) : blend a (-a) X = a * difference X := by
    change a * line X + -a * line (twice X) = a * (line X - line (twice X))
    ring
  obtain ⟨h,j,t⟩ := three A
  unfold passThree
  unfold third B
  refine ⟨?_,?_,?_⟩
  · rw [k,k,h,mul_neg]
  · rw [k,k,j,mul_neg]
  · rw [k,k,t]
    ring

theorem blocked (m : Memory) : together (twice (joint m)) ≠ -together (joint m) := by
  intro e
  have k (X : JointM) : blend 1 1 X = together X := by
    change 1 * line X + 1 * line (twice X) = line X + line (twice X)
    rw [one_mul,one_mul]
  have bad := (reverseIff m 1 1).mp (by rw [k,k,e])
  have c := congrArg (fun x : GaussianInt => x.re) bad
  norm_num at c

end Seeker.Read246
