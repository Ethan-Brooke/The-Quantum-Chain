/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_unextended_paid_test_for_the_product_needs_only_a_collision_and_a_live_common_turn
title: Among the four actual wires any loss and a live simultaneous turn select just the product without an additive extension
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Among the four actual wires any loss and a live simultaneous turn select just the product without an additive extension. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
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

theorem togetherInj (h : ∀ d, number d A = number d B) : A = B := by
  have pieces (d : Bool) : part d A = part d B := by rw [partValue,partValue,h]
  have e := congrArg₂ (· + ·) (pieces false) (pieces true)
  have u (Z : JointM) : part false Z + part true Z = (2 : ℤ) • Z := by simp [part,two_smul]
  rw [u,u] at e
  ext i j
  have z : (2 : ℤ) * A i j = 2 * B i j := by
    simpa using congrArg (fun X : JointM => X i j) e
  omega

theorem operational (p : atJoint C hr x base seedJ a) (q : atJoint C hr x base bothJ b)
    (r : atJoint C hr x base otherJ c) (k : Keep) :
    k = only true ↔
      (∃ (firstRaw secondRaw : JointM) (u v : Local), atJoint C hr x base firstRaw u ∧ atJoint C hr x base secondRaw v ∧
        firstRaw ≠ secondRaw ∧ future C x (history k u) (history k v)) ∧
      ¬ future C x (history k a) (history k b) := by
  obtain ⟨m,n⟩ := cuts p q r k
  constructor
  · rintro rfl
    exact ⟨⟨_,_,_,_,p,r,distinctions.2.1,n.mpr rfl⟩,fun e => (by decide : only true true ≠ false) (m.mp e)⟩
  · rintro ⟨⟨firstRaw,secondRaw,u,v,i,j,ne,f⟩,live⟩
    have t : k true = true := by
      cases e : k true
      · exact (live (m.mpr e)).elim
      · rfl
    have l : k false = false := by
      cases e : k false
      · rfl
      · exfalso
        apply ne
        apply togetherInj
        intro d
        exact (compareAt i j k).mp f d (by cases d <;> assumption)
    funext d
    cases d
    · exact l
    · exact t

end Seeker.Close318
