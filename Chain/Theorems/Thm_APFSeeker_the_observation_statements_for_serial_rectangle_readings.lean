/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_observation_statements_for_serial_rectangle_readings
title: Observation in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Observation160.lean and its original source and build records.
statement: The permitted first record and the six-key prefix on the shifted-strip input do not suffice for the second make at the neighboring strip, even at larger capacity.
-/
import Definitions.Def_APFSeeker_TheObservationForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.Observation160

open APFPaper1.Continuation APFOne APFOne.Quarter APFOne.TubesInSpace

open Seeker.Word160

open Seeker.Patterns139 (links)

open Seeker.Incidence139 (squareFlux)

open Seeker.TrialField140 (liftRoom)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

/-- At the reached second detector the old entry is still present, and the
offered new entry is blank on either route from the named initial book. -/
theorem beforeSecond (r : Route) (A : ℤ → ℤ → ZMod 4) (k : Fin 2) :
    let z := liftRoom (links A) (Trial142.served k)
    (Ledger160.sample r z).1.1.1 Receiver148.detectorKey = true ∧
    (Ledger160.sample r z).1.1.1 (detectorKey r) = false := by
  intro z
  refine ⟨Ledger160.firstBit r z,?_⟩
  have other : detectorKey r ≠ pickupKey r := by cases r <;> decide
  have firstPick : detectorKey r ≠ Receiver148.pickupKey := by cases r <;> decide
  rw [Ledger160.bookAtSample,Function.update_of_ne other,
      Function.update_of_ne (Ne.symm (different r)),Function.update_of_ne firstPick]
  cases r <;> rfl

private theorem bits (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (budget : 7 ≤ cap C gTwo) (A : ℤ → ℤ → ZMod 4)
    (first : Rect616.vertical (links A) 2 0 0 ≠ 0)
    (second : Rect616.vertical (links A) 4 (-4) 0 ≠ 0) :
    InClassQO C gTwo (launch A b) ⟨gTwo,full .across k⟩ ∧
    Executes stepQO (full .across k) (launch A b) (finalRoom A k) ∧
    (finalRoom A k).1.1.1 Receiver148.detectorKey = true ∧
    (finalRoom A k).1.1.1 (detectorKey .across) = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,run,_,_,ad,keep⟩ := Trial160.named C hc hr b k .across A first
  exact ⟨ad.mpr ⟨second,budget⟩,(run _).mpr ⟨second,rfl⟩,(keep second).2.1,(keep second).2.2.1⟩

/-- Even with the first signed value supplied, no function of the two
entries reread in the actual final book certifies equality of the two signed
rectangle sums on all admitted homogeneous, exactly covered, closed inputs. -/
theorem noDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 7 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    ¬ ∃ answer : ZMod 4 → Bool → Bool → Prop, ∀ (A : ℤ → ℤ → ZMod 4) (y : StQ gTwo),
      H3 (squareFlux (links A)) → K3 (squareFlux (links A)) → closure (squareFlux (links A)) →
      InClassQO C gTwo (launch A b) ⟨gTwo,full .across k⟩ →
      Executes stepQO (full .across k) (launch A b) y →
      (answer (Rect616.vertical (links A) 2 0 0) (y.1.1.1 Receiver148.detectorKey)
          (y.1.1.1 (detectorKey .across)) ↔
        Rect616.vertical (links A) 2 0 0 = Rect616.vertical (links A) 4 (-4) 0) := by
  rintro ⟨answer,works⟩
  obtain ⟨hu,hc',u1,c1,_,_,u2,c2⟩ := Signed160.referenceValues 0 0
  obtain ⟨_,ku,cu,_⟩ := Global143.geometry false
  obtain ⟨kc,cc,_⟩ := Tube143.geometry true
  have one : (1 : ZMod 4) ≠ 0 := by decide
  have three : (3 : ZMod 4) ≠ 0 := by decide
  obtain ⟨au,ru,bu,du⟩ := bits C hc hr b k budget (Global143.pattern false) (u1 ▸ one) (u2 ▸ one)
  obtain ⟨ac,rc,bc,dc⟩ := bits C hc hr b k budget (Tube143.pattern true) (c1 ▸ one) (c2 ▸ three)
  have yes := works _ _ hu ku cu au ru
  have flipped := works _ _ hc' kc cc ac rc
  rw [bu,du,u1,u2] at yes
  rw [bc,dc,c1,c2] at flipped
  exact (by decide : (1 : ZMod 4) ≠ 3) (flipped.mp (yes.mpr rfl))

/-- The permitted first record and the six-key prefix on the shifted-strip input
do not suffice for the second make at the neighboring strip, even at larger capacity. -/
theorem shifted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let A := StripRead147.pattern StripControl148.remoteShift
    let x := launch A b
    let z := liftRoom (links A) (Trial142.served k)
    Executes stepQO (toSecond .across k) x (Ledger160.sample .across z) ∧
    (InClassQO C gTwo x ⟨Trial142.context 19,toSecond .across k⟩ ↔ 6 ≤ cap C gTwo) ∧
    ¬ InClassQO C gTwo x ⟨gTwo,full .across k⟩ := by
  intro A x z
  obtain ⟨one,zero⟩ := Signed160.remoteControl 0 0
  have nonzero : Rect616.vertical (links A) 2 0 0 ≠ 0 := by rw [one]; decide
  obtain ⟨_,_,_,_,_,_,mid,_,six,_,_,_,ad,_⟩ := Trial160.named C hc hr b k .across A nonzero
  exact ⟨mid,six,fun h => (ad.mp h).1 zero⟩

end Seeker.Observation160
