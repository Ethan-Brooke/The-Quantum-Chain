/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_only_one_of_the_four_actual_paid_profiles_can_agree_with_the_shared_turn
title: An arbitrary additive stable reading agreeing with just two comparisons has the full product kernel exactly in one case
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: An arbitrary additive stable reading agreeing with just two comparisons has the full product kernel exactly in one case. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_three_reached_joints_determine_the_exact_criterion_on_every_integer_sum
import Theorems.Thm_APFSeeker_the_same_three_preparations_measure_both_independent_contrasts_for_each_last_wire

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

variable {V : Type*} [AddCommGroup V] [IsAddTorsionFree V] {R : JointM →+ V}

theorem calibrationAt (st : stable R)
    (p : atJoint C hr x base seedJ a) (q : atJoint C hr x base bothJ b)
    (r : atJoint C hr x base otherJ c) (k : Keep)
    (h : R seedJ = R bothJ ↔ future C x (history k a) (history k b))
    (j : R seedJ = R otherJ ↔ future C x (history k a) (history k c)) :
    (exactOn R true ↔ k true = true ∧ k false = false) ∧
    (exactOn R false ↔ k true = false ∧ k false = true) := by
  obtain ⟨l,m⟩ := cuts p q r k
  rw [l] at h
  rw [m] at j
  rw [threeIff st,oppositeIff st]
  simp only [Ne,h,j]
  cases k true <;> cases k false <;> decide

end Seeker.Close318
