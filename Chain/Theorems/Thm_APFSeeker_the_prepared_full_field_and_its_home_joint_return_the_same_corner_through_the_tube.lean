/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_prepared_full_field_and_its_home_joint_return_the_same_corner_through_the_tube
title: The tube returns the same home reading on the full prepared field and its localized joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, the original native preparation, the supplied tube links and their six-tick home return.
status: Exact values at one receiving site and the prescribed context.
statement: On the two preparations the tube sends the whole incoming spatial field and the localized home joint to identical readings at the closing site.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_separated_positive_making_gives_the_original_writer_its_same_input_corner
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne APFOne.TubeJoint
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Match128 (source make atMake prepared atPair finished)
open APFSib.Place (toC ix)

namespace Seeker.Tube128

private theorem returnFromMake (b : Bool) :
    let S : TwoWays.Joint2 := if b then (⟨2,2,0,0⟩,⟨2,2,0,0⟩) else (⟨-2,2,0,0⟩,⟨2,-2,0,0⟩)
    let F := tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2 (onlyAtJ site source S)))))
    let J : TwoWays.Joint2 := if b then (⟨-8,8,-8,-8⟩,⟨-8,8,-8,-8⟩)
                             else (⟨-8,-8,8,-8⟩,⟨8,8,-8,8⟩)
    runSecond TubeForm.tubeFormLinks (wordsAt site 2) F site site = J := by
  cases b <;> decide +kernel

theorem fullReturn (b : Bool) (m : Memory) :
    runSecond TubeForm.tubeFormLinks (wordsAt site 2) (prepared b m).1.2 site site =
      (atPair b m).1.2 site site := by
  rw [Match128.atPairHome128]
  change runSecond _ _ (tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (act make (atMake b m)).1.2))))) site site = _
  rw [Match128.madeAtSource128]
  exact returnFromMake b

theorem localReturn (b : Bool) (m : Memory) :
    runSecond TubeForm.tubeFormLinks (wordsAt site 2)
      (onlyAtJ site site ((prepared b m).1.2 site site)) site site =
      (atPair b m).1.2 site site := by
  rw [Match128.atPairHome128,Match128.preparedHome128]
  cases b <;> decide +kernel

theorem spatialRemainder (b : Bool) (m : Memory) :
    (prepared b m).1.2 ≠ onlyAtJ site site ((prepared b m).1.2 site site) := by
  intro same
  have equal := congrFun (congrFun same site) (⟨2,2,4⟩ : V3)
  rw [onlyAtJ,if_neg (by decide : ¬ (site = site ∧ (⟨2,2,4⟩ : V3) = site))] at equal
  change tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (act make (atMake b m)).1.2)))) site ⟨2,2,4⟩ = zeroJ at equal
  rw [Match128.madeAtSource128] at equal
  revert equal
  cases b <;> decide +kernel

theorem signedCorner (b : Bool) (m : Memory) :
    toC (runSecond TubeForm.tubeFormLinks (wordsAt site 2) (prepared b m).1.2 site site)
      (ix true,ix (ctxSideAt site 2)) =
    toC ((finished b m).1.2 site site) (ix true,ix (ctxSideAt site 2)) := by
  rw [fullReturn,Match128.atPairHome128,Match128.finishedField128]
  simp only [onlyAtJ]
  cases b <;> rfl

theorem sameInputReading (b : Bool) (m : Memory) :
    TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site site 0 2 ((prepared b m).1.2 site site) =
      (Seeker.Corner126.score ((finished b m).1.2 site site) true (ctxSideAt site 2) : ℝ) := by
  change Complex.normSq (toC (runSecond _ (wordsAt site 2)
    (onlyAtJ site site ((prepared b m).1.2 site site)) site site)
    (ix true,ix (ctxSideAt site 2))) = _
  rw [localReturn, ← fullReturn, signedCorner, Corner126.complexReading]

end Seeker.Tube128
