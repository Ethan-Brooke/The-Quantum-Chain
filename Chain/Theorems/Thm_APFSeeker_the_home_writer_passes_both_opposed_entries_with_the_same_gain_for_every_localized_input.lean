/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_home_writer_passes_both_opposed_entries_with_the_same_gain_for_every_localized_input
title: Every one cell launch has its two opposed entries passed by the writer with a common gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Every one cell launch has its two opposed entries passed by the writer with a common gain. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_absence_of_a_same_direction_test_characterizes_the_opposed_pair_left_by_the_writer

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

open APFPaper6.TwoWaysGrid (gainPair)
open APFPaper6.TwoWays (jadd cmul)
open APFOne.WriterBoundary (addField)
open APFOne.CornerScalar (joint field num)
open APFOne.LoadedInlet (fly)
open Seeker.Home100 (twoFlightReading)
open Seeker.Derivation (zeroGain)

theorem homeMap (j : TwoWays.Joint2) :
    twoFlightReading (onlyAtJ site site j) = joint zeroGain (gainPair false j) := by
  let t : TwoWays.Joint2 := (⟨1,0,0,0⟩,⟨0,0,0,0⟩)
  let u : TwoWays.Joint2 := (⟨0,0,0,0⟩,⟨0,0,1,0⟩)
  let a := (j.1.r,j.1.x)
  let b := (j.2.y,j.2.z)
  have dec : onlyAtJ site site j =
      addField (onlyAtJ site site (gainPair false j))
        (addField (field a (onlyAtJ site site t)) (field b (onlyAtJ site site u))) := by
    funext p q
    by_cases h : p=site ∧ q=site <;> apply Prod.ext <;> apply Num4.ext <;>
      simp [onlyAtJ,h,gainPair,addField,field,joint,num,jadd,cmul,nadd,t,u,zeroJ,a,b]
  have add (F G : JField) : twoFlightReading (addField F G) =
      jadd (twoFlightReading F) (twoFlightReading G) := by
    simp only [twoFlightReading,fly,Home100.additiveTick]
    rfl
  have scale (v : ℤ × ℤ) (F : JField) : twoFlightReading (field v F) = joint v (twoFlightReading F) := by
    unfold twoFlightReading
    rw [Home100.scaleLap,Home100.scaleLap]
    exact CornerScalar.project ..
  have e : twoFlightReading (onlyAtJ site site t) = zeroJ := by decide +kernel
  have f : twoFlightReading (onlyAtJ site site u) = zeroJ := by decide +kernel
  rw [dec,add,add,scale,scale,e,f,Home100.opposedTransfer]
  apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,zeroJ,cmul,nadd,jadd]

theorem afterService (x y : Room) (j : TwoWays.Joint2)
    (loc : x.1.2 = onlyAtJ site site j) (h : Executes step Coupling.trial x y) :
    y.1.2 = seed (4*j.1.z) (-4*j.1.y) (4*j.2.x) (-4*j.2.r) := by
  rw [← Pair083.reached83 _ h]
  change onlyAtJ site site (twoFlightReading x.1.2) = _
  rw [loc,homeMap]
  apply congrArg (onlyAtJ site site)
  apply Prod.ext <;> apply Num4.ext <;>
    simp [joint,num,zeroGain,gainPair,cmul,raw]

theorem sourceCriterion (x y : Room) (j : TwoWays.Joint2)
    (loc : x.1.2 = onlyAtJ site site j) (h : Executes step Coupling.trial x y) (p q : Bool) :
    (∃ z, Executes step (test p q) (joined y) z) ↔
      if p = q then ¬ (j.2.r = -j.1.y ∧ j.2.x = -j.1.z)
      else ¬ (j.2.r = j.1.y ∧ j.2.x = j.1.z) := by
  have f := congrArg mix (afterService x y j loc h)
  rw [support _ _ _ _ _ f]
  split <;> omega

end Seeker.Fork240
