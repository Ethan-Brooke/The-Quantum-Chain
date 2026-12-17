/-
APF Foundation Ledger — private research, Seeker 237
name: APFSeeker_the_original_held_number_and_the_exact_link_coefficient_for_either_recording
title: Exact coefficients on held signs and a single reference probe for a link acting by its own number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 236, Sib 570 and R191.
statement: Exact coefficients on held signs and a single reference probe for a link acting by its own number.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheOrderedCoefficientOfOneHeldSignAtTheFirstRecording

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

theorem oneRow (u : Signs) : numN (singleWay u) 0 = localNumber u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [numN,Fintype.sum_prod_type,singleWay,localNumber]

theorem readsOwn (s : Room) (k : Fin 2) :
    offeredNumber s k = localNumber (signAt s k) := oneRow (signAt s k)

theorem oriented (m : Bool) (a b : Signs) :
    result m a b = localNumber (chosen m b) * localNumber a := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases m <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem noRawReturn (m : Bool) (a b c : Signs) : localNumber c ≠ result m a b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨u,v⟩
  cases m <;> cases i <;> cases j <;> cases k <;> cases l <;> cases u <;> cases v <;> decide

theorem rawClosedFails (e : GaussianInt → Signs) :
    ¬ ∀ a b, localNumber (e (result false a b)) = localNumber a * localNumber b := by
  intro k
  have h := k origin origin
  exact noRawReturn false origin origin _ (h.trans (oriented false origin origin).symm)

theorem exactCoefficient {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (link : Signs → L) (m : Bool) :
    represents cross link m ↔ ∀ b, numN (carried (link b)) 0 = localNumber (chosen m b) := by
  constructor
  · intro r b
    have k := r origin b
    rw [hact,oriented] at k
    exact mul_right_cancel₀ (by decide : localNumber origin ≠ 0) k
  · intro h a b
    rw [hact,h,oriented]

theorem oneProbe {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (l : L) (u : GaussianInt) :
    cross l (localNumber origin) = u * localNumber origin ↔ numN (carried l) 0 = u := by
  rw [hact]
  exact ⟨mul_right_cancel₀ (by decide : localNumber origin ≠ 0),fun h => by rw [h]⟩

/-- Either coefficient has the form of an actual singleton number.
This does not assign any physical link to a held slot. -/
theorem bothNumbers (m : Bool) (a b : Signs) :
    result m a b = numN (singleWay (chosen m b)) 0 * localNumber a := by
  rw [oneRow,oriented]

end Seeker.Link237
