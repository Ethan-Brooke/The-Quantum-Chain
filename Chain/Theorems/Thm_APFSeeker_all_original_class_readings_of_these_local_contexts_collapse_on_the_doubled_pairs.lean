/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_all_original_class_readings_of_these_local_contexts_collapse_on_the_doubled_pairs
title: A zero sensitive test of a doubled pair already defeats factorization through all original continuations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: A zero sensitive test of a doubled pair already defeats factorization through all original continuations. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_local_operation_contexts_send_one_representative_to_zero_and_the_other_to_any_doubled_pair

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

open APFTwoG (NumG)
open APFTwoG.TwoWays (jcmul jadd)

theorem criterion {T : Type} (C : NNReal) (m : Memory) (f : Composite → T) :
    through C m f ↔ ∀ a b, f (jcmul 2 0 (APFTwoG.TwoWays.pairOf a b)) = f emptyJoint := by
  rw [← allOrNothing f]
  constructor
  · intro k a b
    obtain ⟨read,h⟩ := k a b
    exact (h false).symm.trans ((congrArg read (oldEq C m false)).trans (h true))
  · intro k a b
    refine ⟨fun _ => f (localUse a b (toJ (factors false false))),?_⟩
    intro i
    cases i
    · rfl
    · exact k a b

/-- This corollary uses invariance under one doubling on pairs only. -/
theorem scaleFree {T : Type} (C : NNReal) (m : Memory) (f : Composite → T)
    (h : through C m f)
    (scale : ∀ a b, f (jcmul 2 0 (APFTwoG.TwoWays.pairOf a b)) = f (APFTwoG.TwoWays.pairOf a b)) :
    ∀ a b, f (APFTwoG.TwoWays.pairOf a b) = f emptyJoint :=
  fun a b => (scale a b).symm.trans ((criterion C m f).mp h a b)

/-- A separate branch. Additivity is assumed here without scale invariance. -/
theorem additive (C : NNReal) (m : Memory) (f : Composite → GaussianInt)
    (h : through C m f)
    (add : ∀ x y, f (jadd x y) = f x + f y) :
    ∀ j, f j = 0 := by
  have split (x : Composite) :
      x = jadd (APFTwoG.TwoWays.pairOf ⟨1,0,0,0⟩ x.1)
        (APFTwoG.TwoWays.pairOf ⟨0,0,1,0⟩ x.2) := by
    ext <;> simp [jadd,APFTwoG.gadd,APFTwoG.TwoWays.pairOf,APFTwoG.TwoWays.cmul]
  have twiceEq (j : Composite) : jcmul 2 0 j = jadd j j := by
    ext <;> simp [jcmul,jadd,APFTwoG.TwoWays.cmul,APFTwoG.gadd,two_mul]
  have ez : f emptyJoint = 0 := by
    have e := add emptyJoint emptyJoint
    have q : jadd emptyJoint emptyJoint = emptyJoint := rfl
    rw [q] at e
    exact add_left_cancel (show f emptyJoint + f emptyJoint = f emptyJoint + 0 by rw [← e,add_zero])
  have halt (a b : NumG) : f (APFTwoG.TwoWays.pairOf a b) = 0 := by
    have z := (criterion C m f).mp h a b
    rw [twiceEq,add,ez] at z
    have g := congrArg (fun x : GaussianInt => x.re) z
    have k := congrArg (fun x : GaussianInt => x.im) z
    simp at g k
    ext <;> simp <;> omega
  intro j
  rw [split j,add,halt,halt,add_zero]

end Seeker.Read246
