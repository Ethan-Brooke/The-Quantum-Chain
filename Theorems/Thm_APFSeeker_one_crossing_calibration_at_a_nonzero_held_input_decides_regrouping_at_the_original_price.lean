/-
APF Foundation Ledger — private research, Seeker 237
name: APFSeeker_one_crossing_calibration_at_a_nonzero_held_input_decides_regrouping_at_the_original_price
title: A reference check for each proposed link fixes the grouping test on the unchanged paid receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 236, Sib 570 and R191.
statement: A reference check for each proposed link fixes the grouping test on the unchanged paid receiver.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_original_held_number_and_the_exact_link_coefficient_for_either_recording

set_option autoImplicit false

namespace Seeker.Link237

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
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)

/-- A link law in both payload roles forces the same action. The two
link selections may differ and neither coefficient is stipulated. -/
theorem eitherPayload {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (l r : Signs → L) (F : Signs → Signs → GaussianInt)
    (u : ∀ a b, F a b = cross (l b) (localNumber a))
    (v : ∀ a b, F a b = cross (r a) (localNumber b)) : commonTurn F := by
  have rot (a : Signs) : localNumber (spin a) = (⟨0,1⟩ : GaussianInt) * localNumber a := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> decide
  intro a b
  have eq := (u a b).symm.trans (v a b)
  rw [hact,hact] at eq
  rw [u,v a (spin b),hact,hact,rot,rot,← mul_assoc,mul_comm _ (⟨0,1⟩ : GaussianInt),
    mul_assoc,eq]
  ring

theorem reference {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (l : Signs → L) (m : Bool) (r : represents cross l m) :
    regroup (result m) unpack ↔
      ∀ b, cross (l b) (localNumber origin) = localNumber b * localNumber origin := by
  have k := (exactCoefficient cross carried hact l m).mp r
  rw [Join235.which]
  constructor
  · intro e b
    apply (oneProbe cross carried hact _ _).mpr
    subst m
    exact k b
  · intro all
    have j := (oneProbe cross carried hact _ _).mp (all origin)
    rw [k] at j
    cases m
    · rfl
    · exact ((by decide : localNumber (chosen true origin) ≠ localNumber origin) j).elim

/-- The coefficient is tested using the actual reached first input.
The word records its answer. A new link crossing is not postulated as a word. -/
theorem paidReference {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (l : Signs → L) (m : Bool) (r : represents cross l m)
    {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    (regroup (result m) unpack ↔ ∃ T, allThree hr x s w m T ∧ sensitive T) ∧
    ∀ b, ∃ (u : Word Fr gTwo gTwo) (t : Room),
      paid C hr x (w.append u) t ∧ signAt t 0 = origin ∧ signAt t 1 = b ∧
      paid C hr x ((w.append u).append (recorder m)) (finish m t) ∧
      reading (finish m t) = cross (l b) (offeredNumber t 0) ∧
      (reading (finish m t) = offeredNumber t 1 * offeredNumber t 0 ↔
        numN (carried (l b)) 0 = offeredNumber t 1) := by
  refine ⟨paidCriterion p m,?_⟩
  intro b
  obtain ⟨u,t,q,_,i,j⟩ := pairAfter p origin b
  refine ⟨u,t,q,i,j,recordPaid q m,?_⟩
  rw [readsOwn,readsOwn,valueStored,onPair,i,j,← r]
  exact ⟨rfl,oneProbe cross carried hact _ _⟩

end Seeker.Link237
