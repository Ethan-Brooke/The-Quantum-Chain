/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_the_same_field_number_feeds_the_two_ring_reading_but_the_retained_memory_cannot_supply_it
title: One fixed tally effect distinguishes the original two writes despite identical retained book and mark data
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: One fixed tally effect distinguishes the original two writes despite identical retained book and mark data. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_table_tally_flight_feeds_the_original_write_and_keeps_the_whole_bill
import Theorems.Thm_APFSeeker_a_fixed_effect_reads_the_two_opposed_components_at_the_tally_and_complex_ends

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFPaper1.Continuation APFOne
open APFOne.OccupiedFlight (charge)
open APFOne.FirstPairRecord (start rawJoint)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Derivation (sameWord met qJoint)
open Seeker.Tube038 (seat T)
open Seeker.Return228 (cut made kept keptEnd init launched)

open APFSib.K2OnTallies APFSib.TheFarEndOnTallies Matrix

theorem effectOnTrial :
    ∃ E : TalEf 2, E.val = Matrix.single 0 0 1 ∧
      ∀ b : Bool, ∀ f : Store,
        field f = tickSecondThrough 1 (T 1) (onlyAtJ site site (rawJoint b)) →
        let a := run T lastFive f site site
        (made b named83).1.2 site site = gainPair false (readPair a) ∧
        ∃ s : TalSt 2, s.val = twoNumbers (a.1.2,a.2.1) ∧
          (sizeZ s.val = if b then 48 else 16) ∧
          (readZ s.val E.val = if b then 32 else 0) ∧
          (APFSib.K2Readout.state (APFSib.TheFarEndOnTallies.toC s.val)
            (Matrix.single 0 0 1) = if b then 32 else 0) ∧
          ((tallyFragment 2).weight s E = if b then 2 / 3 else 0) := by
  obtain ⟨E,hE⟩ := firstEffect
  refine ⟨E,hE,?_⟩
  intro b f h a
  have t : field (run T lastFive f) = (cut b named83).1.2 := throughFive T b f h
  have u : gainPair false (readPair a) = kept b := by
    change gainPair false (field (run T lastFive f) site site) = _
    rw [t]
    exact Return227.originalAlone b
  obtain ⟨ne,sz,rd,st,rat⟩ := outputs b _ (selected b a u)
  refine ⟨(Return228.fresh b named83).2.2.trans u.symm,
    ⟨_,ne⟩,rfl,sz,?_,st,?_⟩
  · rw [hE]
    exact rd
  · change (readQ (twoNumbers (a.1.2,a.2.1)) E.val : ℝ) = _
    rw [hE,rat]
    cases b <;> norm_num

theorem noMemory :
    (made false named83).1.1 = (made true named83).1.1 ∧
    (made false named83).2 = (made true named83).2 ∧
    ¬ ∃ d : Room → ℝ,
      (∀ x y : Room, x.1.1 = y.1.1 → x.2 = y.2 → d x = d y) ∧
      ∀ b : Bool, d (made b named83) = if b then 2 / 3 else 0 := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨d,agree,hd⟩
  have bad := agree (made false named83) (made true named83) rfl rfl
  rw [hd,hd] at bad
  norm_num at bad

end Seeker.Held230
