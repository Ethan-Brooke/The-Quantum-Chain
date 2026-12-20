/-
APF Foundation Ledger — private research, Sib
name: APFSib_AStepThatTurnsBothMembersOnEachSheetAndTheMachineOfJointsWithItsStepsAndTests
title: A step that turns both members, on each sheet, and the machine of joints with its steps and tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:33): "Yes let's add that - and make sure it's captured by the predictor also",
 on this seat's two notes on record 235 (way C: "The two members at one place are alike: a quarter turn of both is
 a half turn of the joint"). The sums-of-pairs packet (Closet 50240d3), this seat's locality packet (Closet
 7a8b0ae), and the predictor on file (`APFSib.Predictor`, 18 December).
status: definitions only.
statement: Supplied definitions.
 1. TurnsBothOnPairs F: a step F of the joint, additive, that on every pair turns both members a quarter turn:
    F (pair x y) = pair (i x) (i y).
 2. TurnsBothOnOtherSheetPairs G: the same on the other sheet: G (pairC x y) = pairC (i x) (i y).
 3. The machine of joints: its states are joints; its steps are additive steps of the joint, a step acting on a
    joint by applying it; its reading of a joint is the joint's K2 reading of every joint test.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_StepsAndTestsOfTheTwoMembersOnPairsTheFirstMembersViewOfAJointTestAndRealMembers
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings

set_option autoImplicit false

namespace APFSib.LikeMembers

open Matrix Complex APFSib.SumsOfPairs

/-- 1. A step that turns both members a quarter turn, on every pair. -/
def TurnsBothOnPairs (F : (J → ℂ) →+ (J → ℂ)) : Prop :=
  ∀ x y : Fin 2 → ℂ, F (pair x y) = pair (I • x) (I • y)

/-- 2. The same on the other sheet. -/
def TurnsBothOnOtherSheetPairs (G : (J → ℂ) →+ (J → ℂ)) : Prop :=
  ∀ x y : Fin 2 → ℂ, G (pairC x y) = pairC (I • x) (I • y)

/-- 3. A step of the machine of joints: apply it. -/
def jointStep (a : (J → ℂ) →+ (J → ℂ)) (v : J → ℂ) : J → ℂ := a v

/-- 3. The reading of the machine of joints: the K2 reading of every joint test. -/
def jointRead (v : J → ℂ) : Matrix J J ℂ → ℂ := fun M => jread v M

end APFSib.LikeMembers
