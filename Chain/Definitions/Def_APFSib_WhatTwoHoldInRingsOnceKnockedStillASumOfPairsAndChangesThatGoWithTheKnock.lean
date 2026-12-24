/-
name: APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock
title: What two hold in rings, once knocked still a sum of pairs, and changes that go with the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10's second sentence from "and nothing more", Closet e6b81ef8f, 22 December 2026, on the author's word to him of 20:47, "Check the p10 logbook first"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 over, both: the two changed over, and both knocked. Hold: a change that adds and goes with the knock. TwoHold: the three conditions. ring, rings: one ring's knock, and two rings knocked at once.
 theProduct, theMirror, theMirrorTwice, bothSheets, withTheFirstSign: readings of the joint, for the controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Definitions.Def_APFSib_WhatTwoHeldRingsHoldTogetherAskedFiveThingsTheProductAndTheTwoAgreements
import Theorems.Thm_APFSib_what_two_held_rings_hold_together_under_five_conditions_that_name_no_way_round_is_the_product_or_the_two_agreements_and_one_question_tells_them_apart

set_option autoImplicit false

namespace APFSib.NothingMoreThanPairs

open APFSib.WaysToHoldTogether

abbrev Joint := Fin 2 → Fin 2 → ℤ

/-- the two changed over -/
def over (A : Joint) : Joint := fun i j => A j i

/-- each of the two takes one knock -/
def both (A : Joint) : Joint := turnFirst (turnSecond A)

/-- a change of what the rings hold that goes with their knock -/
def Hold {W : Type*} [AddCommGroup W] (knock P : W →+ W) : Prop := ∀ w, P (knock w) = knock (P w)

/-- What two hold together. No way round is named, and nothing is said of a turn of one alone. -/
structure TwoHold {W : Type*} [AddCommGroup W] (knock : W →+ W) (J : Joint →+ W) : Prop where
  /-- their rings knocked once, taken some number of times over, hold a sum of pairs again -/
  nothing_more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • knock (J A)
  /-- changing the two over is a hold of what they hold: the names of the rings may change -/
  change_over : ∃ P : W →+ W, Hold knock P ∧ ∀ A, J (over A) = P (J A)
  /-- when both take a knock, what they hold takes some hold; which one is not said -/
  both_knock : ∃ Q : W →+ W, Hold knock Q ∧ ∀ A, J (both A) = Q (J A)

section

variable {W : Type*} [AddCommGroup W] {knock : W →+ W} {J : Joint →+ W}

def e00 : Joint := ![![1,0],![0,0]]

def e01 : Joint := ![![0,1],![0,0]]

def e10 : Joint := ![![0,0],![1,0]]

def e11 : Joint := ![![0,0],![0,1]]

end

/-- one ring's number, and its knock -/
def ring : ℤ × ℤ →+ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  map_zero' := rfl
  map_add' x y := by ext <;> (simp; try ring)

/-- two rings, each knocked once -/
def rings : (ℤ × ℤ) × (ℤ × ℤ) →+ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun z := (ring z.1, ring z.2)
  map_zero' := by simp
  map_add' x y := by simp

/-- the product z·w, the mirror z·w̄, and z·w̄ beside z̄·w, each as an adding reading of the joint -/
def theProduct : Joint →+ ℤ × ℤ where
  toFun A := (A 0 0 - A 1 1, A 0 1 + A 1 0)
  map_zero' := rfl
  map_add' x y := by ext <;> (simp; try ring)

def theMirror : Joint →+ ℤ × ℤ where
  toFun A := (A 0 0 + A 1 1, A 1 0 - A 0 1)
  map_zero' := rfl
  map_add' x y := by ext <;> (simp; try ring)

def theMirrorTwice : Joint →+ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun A := (theMirror A, theMirror (over A))
  map_zero' := by ext <;> simp [theMirror, over]
  map_add' x y := by ext <;> (simp [theMirror, over]; try ring)

def bothSheets : Joint →+ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun A := (theProduct A, theMirror A)
  map_zero' := by simp
  map_add' x y := by simp

/-- Void's receiver that keeps the product and the first sign beside it (void/exchange-mates-316). -/
def withTheFirstSign : Joint →+ ℤ × ℤ where
  toFun A := (A 0 0 - A 1 1 + A 0 0, A 0 1 + A 1 0)
  map_zero' := rfl
  map_add' x y := by ext <;> (simp; try ring)

end APFSib.NothingMoreThanPairs
