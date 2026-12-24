/-
name: APFSeeker_To_count_the_marks_of_two_members_at_each_place_one_at_least_and_both_keeps_of_the_two_just_their_total
title: To count the marks of two members at each place, one at least and both, keeps of the two just their total
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 symm, preserves, component, matchBits, loss.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoMembersBundledAsOneAtLeastAndBothAtEachPlace
import Theorems.Thm_APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other
import Definitions.Def_APFSeeker_TwoFamiliesOfTwoMembersOnTwoRingsWithOneNumber

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem symm (x y : Outs n) : bundle x y = bundle y x := by
  apply Prod.ext <;> funext i <;> simp [bundle,Bool.and_comm,Bool.or_comm]

theorem preserves (x y : Outs n) : together (bundle x y) = together (x,y) := by
  funext i
  change ph (x (i,false) || y (i,false)) (x (i,true) || y (i,true)) +
    ph (x (i,false) && y (i,false)) (x (i,true) && y (i,true)) =
      ph (x (i,false)) (x (i,true)) + ph (y (i,false)) (y (i,true))
  cases x (i,false) <;> cases x (i,true) <;> cases y (i,false) <;> cases y (i,true) <;>
    simp [ph,add_comm]

theorem component (a b c d t : Bool) :
    let z := ph a b + ph c d
    code (if t then b else a) (if t then d else c) =
      1 - z.re / 2 + (if t then -z.im else z.im) / 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> norm_num [ph,code]

theorem matchBits {a b c d : Bool} (e : code a b = code c d) :
    (a || b) = (c || d) ∧ (a && b) = (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [code] at *

theorem loss (x y z w : Outs n) :
    bundle x y = bundle z w ↔ together (x,y) = together (z,w) := by
  constructor
  · intro h
    rw [← preserves,← preserves z w,h]
  · intro h
    have tally (i : Rd n) : code (x i) (y i) = code (z i) (w i) := by
      obtain ⟨r,t⟩ := i
      have a := component (x (r,false)) (x (r,true)) (y (r,false)) (y (r,true)) t
      have b := component (z (r,false)) (z (r,true)) (w (r,false)) (w (r,true)) t
      have e := congrFun h r
      simp only [together,Pi.add_apply,phases] at e
      rw [e] at a
      cases t <;> exact a.trans b.symm
    exact Prod.ext (funext fun i => (matchBits (tally i)).1) (funext fun i => (matchBits (tally i)).2)

end Seeker.Raw376
