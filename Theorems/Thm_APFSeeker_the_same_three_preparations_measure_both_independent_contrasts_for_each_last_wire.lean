/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_same_three_preparations_measure_both_independent_contrasts_for_each_last_wire
title: The very same three preparations check the two distinct contrasts for all four final choices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The very same three preparations check the two distinct contrasts for all four final choices. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_receiver_has_exactly_the_paid_futures_of_whichever_joint_numbers_the_last_wire_keeps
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

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}
variable {a b c : Local} {A B : JointM} {base : Room}

theorem complete (p : atJoint C hr x base A w) (k : Keep) :
    closesAt C hr x (history k w) := by
  obtain ⟨z,r,_⟩ := p
  exact ⟨finishAt k z, post k r⟩

theorem compareAt (p : atJoint C hr x base A w) (q : atJoint C hr x base B v) (k : Keep) :
    future C x (history k w) (history k v) ↔
      ∀ d, k d = true → number d A = number d B := by
  obtain ⟨s,h,g,rfl⟩ := p
  obtain ⟨t,l,j,rfl⟩ := q
  exact paidIff k h l (g.trans j.symm)

theorem cuts (p : atJoint C hr x base seedJ a) (q : atJoint C hr x base bothJ b)
    (r : atJoint C hr x base otherJ c) (k : Keep) :
    (future C x (history k a) (history k b) ↔ k true = false) ∧
    (future C x (history k a) (history k c) ↔ k false = false) := by
  obtain ⟨_,_,_,u,v,i,j⟩ := distinctions
  rw [compareAt p q k, compareAt p r k]
  constructor
  · simp [Bool.forall_bool,u,v]
  · simp [Bool.forall_bool,i,j]

end Seeker.Close318
