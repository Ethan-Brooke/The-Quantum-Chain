/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_the_fixed_companion_is_nonzero_and_the_same_on_both_runs_but_the_signed_comparison_differs
title: The held companion supplies a fixed nonzero number but its field comparison differs between the two responses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: The held companion supplies a fixed nonzero number but its field comparison differs between the two responses.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_replacing_the_joint_turn_preserves_every_further_admission_and_the_whole_spent_union

set_option autoImplicit false

namespace Seeker.Raw239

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
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

theorem referenceNZ (s : Room) (j : Fin 2) : offeredNumber s j ≠ 0 := by
  rw [readsOwn]
  generalize signAt s j = a
  rcases a with ⟨u,v⟩
  cases u <;> cases v <;> decide

theorem sameCompanion {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) (e : Bool) :
    signAt (pressed j e s) j = signAt s j ∧
    offeredNumber (pressed j e s) j = offeredNumber s j ∧ offeredNumber s j ≠ 0 ∧
    offeredNumber (pressed j e s) k = quarter * offeredNumber s k := by
  obtain ⟨a,b⟩ := pressSign p k j ne e
  refine ⟨b,?_,referenceNZ s j,?_⟩
  · rw [readsOwn,readsOwn,b]
  · rw [readsOwn,readsOwn,a]
    generalize signAt s k = c
    rcases c with ⟨u,v⟩
    cases u <;> cases v <;> decide

theorem firstComparison {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) :
    referenceAnswer j (beat true s) = referenceAnswer j s := by
  have g : amplitude (beat true s) = quarter * amplitude s := ampTurn s (beat true s).2
  have r : offeredNumber (beat true s) j = quarter * offeredNumber s j := by
    rw [readsOwn,readsOwn,pressReading s p.2.2.1.2.2 j true]
    generalize signAt s j = c
    rcases c with ⟨u,v⟩
    cases u <;> cases v <;> decide
  unfold referenceAnswer
  rw [g,r,star_mul,show star quarter = -quarter by decide]
  calc
    _ = -(quarter * quarter) * (amplitude s * star (offeredNumber s j)) := by ring
    _ = _ := by rw [show -(quarter * quarter) = 1 by decide,one_mul]

theorem referenceTurn {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) :
    referenceAnswer j (pressed j true s) = quarter * referenceAnswer j s ∧
    referenceAnswer j (pressed j false s) = referenceAnswer j s := by
  unfold referenceAnswer
  rw [(sameCompanion p k j ne true).2.1,(sameCompanion p k j ne false).2.1,turnAfter,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem comparisonIff {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) :
    referenceAnswer j (pressed j true s) = referenceAnswer j (pressed j false s) ↔
      amplitude s = 0 := by
  obtain ⟨a,b⟩ := referenceTurn p k j ne
  rw [a,b]
  constructor
  · intro h
    by_contra hn
    have nz : referenceAnswer j s ≠ 0 :=
      mul_ne_zero hn (star_ne_zero.mpr (referenceNZ s j))
    exact (show quarter ≠ 1 by decide) (mul_right_cancel₀ nz (h.trans (one_mul _).symm))
  · intro h
    simp only [referenceAnswer,h,zero_mul,mul_zero]

end Seeker.Raw239
