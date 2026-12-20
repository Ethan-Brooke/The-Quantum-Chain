/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_original_paid_profile_keeps_every_interior_test_after_any_admitted_return_to_the_two_ring_context
title: All eighteen cells can still be queried after a common in-budget return with the three original addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: All eighteen cells can still be queried after a common in-budget return with the three original addresses. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_B01_input_gives_every_subsequent_physical_law_including_its_domain_a_unique_value_on_each_object
import Theorems.Thm_APFSeeker_turn_sharing_for_a_reading_of_the_reached_signs_is_exactly_dependence_on_the_joint_product
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFSeeker_the_incoming_field_selects_the_fourth_address_record_on_the_original_served_trial

set_option autoImplicit false

namespace Seeker.Prediction312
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
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)

theorem uniqueEnd {g h : Ctx} (w : Word Fr g h) {x : St g} {s t : St h}
    (a : Executes step w x s) (b : Executes step w x t) : s = t := by
  induction w with
  | nil => exact a.symm.trans b
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,e⟩ := a
    obtain ⟨y,⟨_,rfl⟩,d⟩ := b
    exact ih e d

/-- An already spent key can be used at this cut without any fresh allowance. -/
theorem atCut {C : NNReal} {x z : Room} {w : Word Fr gTwo gTwo}
    (exec : Executes step w x z) (paidW : InClass C gTwo x ⟨gTwo,w⟩)
    (spent : keys ⊆ charge w) (j : Fin 18) :
    (remaining C x w ⟨gTwo,cellTest90 j⟩ ↔ value (z.2.2 j) = true) ∧
    charge (w.append (cellTest90 j)) = charge w := by
  have sub := Finset.Subset.trans (cellTestKeys90 j) spent
  have k : charge (w.append (cellTest90 j)) = charge w := by
    rw [charge_append, Finset.union_eq_left.mpr sub]
  have ok : calibration gTwo (charge w) ≤ cap C gTwo := paidW.2
  have small : calibration gTwo (charge (cellTest90 j)) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) ok
  refine ⟨?_,k⟩
  rw [← cellTestRuns90 C]
  constructor
  · rintro ⟨⟨r,h⟩,_⟩
    obtain ⟨v,go,last⟩ := (executes_append step _ _ _ _).mp h
    have e := uniqueEnd w exec go
    exact ⟨⟨r,e.symm ▸ last⟩,small⟩
  · rintro ⟨⟨r,h⟩,_⟩
    refine ⟨⟨r,(executes_append step _ _ _ _).mpr ⟨z,exec,h⟩⟩,?_⟩
    change calibration gTwo (charge (w.append (cellTest90 j))) ≤ cap C gTwo
    rw [k]
    exact ok

theorem allCells {C : NNReal} {x y s t : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (a : Executes step w x s) (b : Executes step v y t)
    (ad : InClass C gTwo x ⟨gTwo,w⟩) (bd : InClass C gTwo y ⟨gTwo,v⟩)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v) :
    ∀ j, value (s.2.2 j) = value (t.2.2 j) := by
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [← (atCut a ad ka j).1,← (atCut b bd kb j).1,e]

end Seeker.Prediction312
