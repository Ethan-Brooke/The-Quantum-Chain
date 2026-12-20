/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_the_double_knock_reverses_one_reading_and_fixes_the_other_on_the_same_raw_pair
title: On all held sign pairs one nonzero component reverses and the other stays fixed under the two knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: On all held sign pairs one nonzero component reverses and the other stays fixed under the two knocks.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_a_single_raw_array_outside_the_conjugate_kernel_tests_the_second_orientation
import Definitions.Def_APFSeeker_TwoExactChecksOfTheFourHeldProductsAroundTheTwoNativeKnocks

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

theorem twoComponents (A : JointM) :
    productReading (twice A) = -productReading A ∧
    conjReading (twice A) = conjReading A := by
  constructor <;> ext <;>
    simp [twice,knockFirst,knockSecond,productReading,conjReading] <;> ring

theorem reconstruct (A B : JointM) :
    A = B ↔ productReading A = productReading B ∧ conjReading A = conjReading B := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨p,q⟩
  have a := congrArg (fun z : GaussianInt => z.re) p
  have b := congrArg (fun z : GaussianInt => z.im) p
  have c := congrArg (fun z : GaussianInt => z.re) q
  have d := congrArg (fun z : GaussianInt => z.im) q
  simp only [productReading,conjReading] at a b c d
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega

theorem bothLive (m : Memory) :
    productReading (joint m) ≠ 0 ∧ conjReading (joint m) ≠ 0 ∧
    twice (joint m) ≠ joint m ∧ twice (joint m) ≠ -joint m := by
  rw [joint,parts,parts]
  cases (context89 m 0).2 3 <;> cases (context89 m 0).2 7 <;>
    cases (context89 m 1).2 3 <;> cases (context89 m 1).2 7 <;> decide

theorem atPair (m : Memory) (R : JointM →+ GaussianInt)
    (first : ∀ C, R (knockFirst C) = ⟨0,1⟩ * R C) :
    R (twice (joint m)) = -R (joint m) ↔
      ∀ D, R (knockSecond D) = ⟨0,1⟩ * R D := by
  exact (localIff R first (joint m)).trans (or_iff_right (bothLive m).2.1)

end Seeker.Test231
