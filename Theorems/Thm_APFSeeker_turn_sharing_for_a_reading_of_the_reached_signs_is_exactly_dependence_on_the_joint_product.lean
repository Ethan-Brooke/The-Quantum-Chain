/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_turn_sharing_for_a_reading_of_the_reached_signs_is_exactly_dependence_on_the_joint_product
title: Exactly the readings that share a turn on the paid source depend only on the product, without an additivity premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: Exactly the readings that share a turn on the paid source depend only on the product, without an additivity premise.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_launch_reaches_all_sixteen_sign_pairs_with_the_same_paid_key_union

set_option autoImplicit false

namespace Seeker.Keep233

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

theorem moving {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (F : Signs → Signs → A)
    (law : share C hr x F) (a b : Signs) : F (spin a) b = F a (spin b) := by
  obtain ⟨v,t,q,_,l,r,_⟩ := sixteen p a b
  have h := law v t q
  have liveH := q.2.2.1.2.2
  unfold onPair at h
  rw [signTurn t liveH 0,signTurn t liveH 1,signOther t 0 1 (by decide),
    signOther t 1 0 (by decide),l,r] at h
  exact h

theorem canonical {A : Type} (F : Signs → Signs → A)
    (law : ∀ a b, F (spin a) b = F a (spin b)) (a b : Signs) :
    F a b = F (false,false)
      (decide ((times a b).re + (times a b).im < 0),
       decide ((times a b).im - (times a b).re < 0)) := by
  let o : Signs := (false,false)
  have orbit : a = o ∨ a = spin o ∨ a = spin (spin o) ∨ a = spin (spin (spin o)) :=
    four o a
  rcases orbit with rfl|rfl|rfl|rfl
  · apply congrArg (F o)
    rcases b with ⟨u,v⟩
    cases u <;> cases v <;> rfl
  · rw [law]
    apply congrArg (F o)
    rcases b with ⟨u,v⟩
    cases u <;> cases v <;> rfl
  · rw [law,law]
    apply congrArg (F o)
    rcases b with ⟨u,v⟩
    cases u <;> cases v <;> rfl
  · rw [law,law,law]
    apply congrArg (F o)
    rcases b with ⟨u,v⟩
    cases u <;> cases v <;> rfl

theorem balance {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (F : Signs → Signs → A) :
    share C hr x F ↔ ∃ D : GaussianInt → A, ∀ a b, F a b = D (times a b) := by
  constructor
  · intro h
    exact ⟨fun z => F (false,false) (decide (z.re+z.im < 0),decide (z.im-z.re < 0)),
      canonical F (moving p F h)⟩
  · rintro ⟨D,h⟩ v t q
    unfold onPair
    rw [h,h,← multiply,← multiply,(equalTurns t q.2.2.1.2.2).1]

theorem fromLaunch {A : Type} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (F : Signs → Signs → A) :
    share C hr (start site b named83) F ↔
      ∃ D : GaussianInt → A, ∀ a c, F a c = D (times a c) :=
  balance (launch C hc hr b).2.2.2.2.2.2.2.2.2.2.2 F

end Seeker.Keep233
