/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_second_recording_separates_two_histories_only_in_one_order_at_the_original_charge
title: The same receiver admits the second check on just one of two previously tied triples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: The same receiver admits the second check on just one of two previously tied triples.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_a_single_returned_sign_against_its_own_quarter_turn_tests_both_orders
import Theorems.Thm_APFSeeker_the_two_repeated_readings_on_the_served_receiver_have_their_exact_admission_tests

set_option autoImplicit false

namespace Seeker.Join235

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234

theorem exactValues :
    second true true origin origin origin = ⟨0,-2⟩ ∧
    second true true (spin origin) origin (spin origin) = ⟨0,-2⟩ ∧
    second true false origin origin origin = ⟨0,2⟩ ∧
    second true false origin (spin origin) (spin origin) = ⟨0,-2⟩ ∧
    second false true origin origin origin = ⟨0,2⟩ ∧
    second false true (spin origin) origin (spin origin) = ⟨0,-2⟩ ∧
    second false false origin origin origin = ⟨0,2⟩ ∧
    second false false origin (spin origin) (spin origin) = ⟨0,-2⟩ := by decide

theorem split {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    ∃ (v₁ v₂ w₁ w₂ : Word Fr gTwo gTwo) (t₁ t₂ z₁ z₂ : Room),
      process hr x s true true origin origin origin v₁ t₁ ∧
      process hr x s true true (spin origin) origin (spin origin) v₂ t₂ ∧
      process hr x s true false origin origin origin w₁ z₁ ∧
      process hr x s true false origin (spin origin) (spin origin) w₂ z₂ ∧
      (∀ (k : Ctx) (u : Word Fr gTwo k),
        InClass C gTwo x ⟨k,(v₁.append (recorder true)).append u⟩ ↔
        InClass C gTwo x ⟨k,(v₂.append (recorder true)).append u⟩) ∧
      paid C hr x (offered w₁ true) (readAt (finish true z₁)) ∧
      ¬ InClass C gTwo x ⟨gTwo,offered w₂ true⟩ ∧ charge (offered w₂ true) = keys := by
  obtain ⟨v₁,t₁,l⟩ := realize p true true origin origin origin
  obtain ⟨v₂,t₂,n⟩ := realize p true true (spin origin) origin (spin origin)
  obtain ⟨w₁,z₁,r⟩ := realize p true false origin origin origin
  obtain ⟨w₂,z₂,t⟩ := realize p true false origin (spin origin) (spin origin)
  obtain ⟨f,g,h,k,_⟩ := exactValues
  refine ⟨v₁,v₂,w₁,w₂,t₁,t₂,z₁,z₂,l,n,r,t,(allNext l n).mpr (f.trans g.symm),
    (testSecond r).2.2 ?_,?_,(testSecond t).2.1⟩
  · rw [h]
    decide
  · rw [(testSecond t).1,k]
    decide

theorem which (m : Bool) : regroup (result m) unpack ↔ m = false := by
  cases m
  · exact iff_of_true positiveTies rfl
  · exact iff_of_false (noCommonDecoder unpack) (by decide)

theorem selected {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (m : Bool) :
    regroup (result m) unpack ↔ share C hr x (result m) :=
  (which m).trans (neitherChosen p m).2.2.2.1.symm

end Seeker.Join235
