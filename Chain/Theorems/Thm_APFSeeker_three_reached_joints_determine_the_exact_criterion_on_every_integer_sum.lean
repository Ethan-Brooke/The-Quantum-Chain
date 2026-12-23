/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_three_reached_joints_determine_the_exact_criterion_on_every_integer_sum
title: Which distinctions survive on three reached joints determines the equality test for every integer sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Which distinctions survive on three reached joints determines the equality test for every integer sum. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_three_distinct_joints_reach_the_same_service_cut_from_the_original_held_pair

set_option autoImplicit false

namespace Seeker.Close318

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
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {V : Type*} [AddCommGroup V] [IsAddTorsionFree V] {R : JointM →+ V}

/-- Neither comparison asks which of two single knock words was used. -/
theorem threeIff (st : stable R) :
    exactOn R true ↔ R seedJ = R otherJ ∧ R seedJ ≠ R bothJ := by
  obtain ⟨_,ne,_,_,dif,_,eq⟩ := distinctions
  constructor
  · intro h
    exact ⟨(h _ _).mpr eq,fun e => dif ((h _ _).mp e)⟩
  · intro h
    exact (sharp st).mpr ⟨fun inj => ne (inj h.1),seedJ,Ne.symm h.2⟩

theorem oppositeIff (st : stable R) :
    exactOn R false ↔ R seedJ = R bothJ ∧ R seedJ ≠ R otherJ := by
  obtain ⟨ne,_,_,eq,_,dif,_⟩ := distinctions
  constructor
  · intro h
    exact ⟨(h _ _).mpr eq,fun e => dif ((h _ _).mp e)⟩
  · intro h
    apply select st false (fun inj => ne (inj h.1)) (X := seedJ)
    have e : part false seedJ = seedJ - otherJ := by
      change seedJ + bothJ = seedJ - -bothJ
      rw [sub_neg_eq_add]
    rw [e,map_sub,sub_ne_zero]
    exact h.2

end Seeker.Close318
