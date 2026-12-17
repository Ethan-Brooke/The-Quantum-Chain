/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_two_comparisons_on_the_reached_self_pair_decide_turn_sharing_for_every_additive_reading_with_cancellable_doubling
title: Two comparisons on the reached pair decide sharing on every integer block when doubling cancels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: Two comparisons on the reached pair decide sharing on every integer block when doubling cancels.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_the_same_symmetric_offer_cannot_see_a_swap_until_an_address_is_used_again

set_option autoImplicit false

namespace Seeker.Self232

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

theorem differences (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    joint (earlyRoom s 0).2 - joint (earlyRoom s 1).2 =
      (!![0,-1;1,0] : JointM) + !![0,-1;1,0] ∧
    joint (lateRoom s 0).2 - joint (lateRoom s 1).2 =
      (!![-1,0;0,-1] : JointM) + !![-1,0;0,-1] := by
  obtain ⟨l,r⟩ := pairAction _ (twinsHeld s h)
  change joint (spun s 0).2 = _ at l
  change joint (spun s 1).2 = _ at r
  obtain ⟨p,_,v⟩ := earlyAction s h 0
  obtain ⟨q,_,w⟩ := earlyAction s h 1
  rw [p,q,v,w,l,r,selfPair,parts]
  cases (context89 s.2 0).2 3 <;> cases (context89 s.2 0).2 7 <;> decide

/-- The two trials use held sign pairs. Their difference vectors are doubled, not primitive. -/
theorem atCuts {T : Type*} [AddCommGroup T] (R : JointM →+ T)
    (cancel : ∀ a : T, a + a = 0 → a = 0)
    (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    (∀ X, R (knockFirst X) = R (knockSecond X)) ↔
      R (joint (earlyRoom s 0).2) = R (joint (earlyRoom s 1).2) ∧
      R (joint (lateRoom s 0).2) = R (joint (lateRoom s 1).2) := by
  obtain ⟨u,v⟩ := differences s h
  constructor
  · intro g
    obtain ⟨l,r⟩ := pairAction _ (twinsHeld s h)
    change joint (spun s 0).2 = _ at l
    change joint (spun s 1).2 = _ at r
    obtain ⟨p,_,e⟩ := earlyAction s h 0
    obtain ⟨q,_,f⟩ := earlyAction s h 1
    rw [p,q,e,f,l,r]
    have commute (X : JointM) : knockFirst (knockSecond X) = knockSecond (knockFirst X) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [knockFirst,knockSecond]
    exact ⟨g _,(g _).trans (congrArg R (commute _).symm)⟩
  · rintro ⟨a,b⟩ X
    have kernel (x y z : JointM) (e : x - y = z + z) (r : R x = R y) : R z = 0 := by
      apply cancel
      rw [← map_add,← e,map_sub,r,sub_self]
    have j := kernel _ _ _ u a
    have d := kernel _ _ _ v b
    have gen : knockFirst X - knockSecond X =
        (X 1 0 - X 0 1) • (!![-1,0;0,-1] : JointM) +
        (X 0 0 + X 1 1) • (!![0,-1;1,0] : JointM) := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [knockFirst,knockSecond] <;> ring
    rw [← sub_eq_zero,← map_sub,gen,map_add,map_zsmul,map_zsmul,d,j]
    simp

/-- If the first action is already a function of this reading, just the first equality suffices. -/
theorem firstSuffices {T : Type*} [AddCommGroup T] (R : JointM →+ T)
    (cancel : ∀ a : T, a + a = 0 → a = 0)
    (turn : T → T) (act : ∀ X, R (knockFirst X) = turn (R X))
    (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    (∀ X, R (knockSecond X) = turn (R X)) ↔
      R (joint (earlyRoom s 0).2) = R (joint (earlyRoom s 1).2) := by
  have transfer (k : Fin 2) : R (joint (lateRoom s k).2) = turn (R (joint (earlyRoom s k).2)) := by
    obtain ⟨e,_,f⟩ := earlyAction s h k
    rw [f,e,act]
  constructor
  · exact fun g => ((atCuts R cancel s h).mp (fun x => (act x).trans (g x).symm)).1
  · intro eq x
    have b := (transfer 0).trans ((congrArg turn eq).trans (transfer 1).symm)
    exact ((atCuts R cancel s h).mpr ⟨eq,b⟩ x).symm.trans (act x)

end Seeker.Self232
