/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_the_same_symmetric_offer_cannot_see_a_swap_until_an_address_is_used_again
title: Equal symmetric answers on the exchanged cuts separate after one common addressed turn with products still equal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: Equal symmetric answers on the exchanged cuts separate after one common addressed turn with products still equal.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_a_symmetric_read_of_the_two_copies_and_their_actual_native_actions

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

open APFMark.Inside (signZ)

theorem twinsHeld (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    ∀ j, held (context89 (twins s).2 j) := by
  intro i
  rw [(copied s).2.1 i]
  exact h 0

theorem selfPair (s : Room) :
    joint (twins s).2 = pairM (num s.2 0) (num s.2 0) := by
  rw [joint,parts,parts,(copied s).2.1 0,(copied s).2.1 1,parts]

theorem values (s : Room) :
    let A := joint (twins s).2
    (knockFirst A).transpose = knockSecond A ∧
    dot (knockFirst A) = 0 ∧ dot (knockSecond A) = 0 ∧
    dot (knockFirst (knockFirst A)) = -2 ∧ dot (knockFirst (knockSecond A)) = 2 ∧
    productReading (knockFirst A) = productReading (knockSecond A) ∧
    productReading (knockFirst (knockFirst A)) = productReading (knockFirst (knockSecond A)) := by
  rw [selfPair,parts]
  cases (context89 s.2 0).2 3 <;> cases (context89 s.2 0).2 7 <;> decide

theorem earlyAction (s : Room) (h : ∀ j, held (context89 s.2 j)) (k : Fin 2) :
    joint (earlyRoom s k).2 = joint (spun s k).2 ∧
    (∀ j, held (context89 (earlyRoom s k).2 j)) ∧
    joint (lateRoom s k).2 = knockFirst (joint (spun s k).2) := by
  obtain ⟨_,_,eq,p⟩ := kept (spun s k)
  have g : ∀ j, held (context89 (earlyRoom s k).2 j) := by
    rw [earlyRoom,eq]
    exact heldAfter k _ (twinsHeld s h)
  exact ⟨p,g,(pairAction _ g).1.trans (congrArg knockFirst p)⟩

theorem cuts (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    let a := joint (earlyRoom s 0).2
    let b := joint (earlyRoom s 1).2
    let c := joint (lateRoom s 0).2
    let d := joint (lateRoom s 1).2
    a.transpose = b ∧ dot a = 0 ∧ dot b = 0 ∧ dot c = -2 ∧ dot d = 2 ∧
    productReading a = productReading b ∧ productReading c = productReading d := by
  obtain ⟨l,r⟩ := pairAction _ (twinsHeld s h)
  change joint (spun s 0).2 = _ at l
  change joint (spun s 1).2 = _ at r
  obtain ⟨p,_,v⟩ := earlyAction s h 0
  obtain ⟨q,_,w⟩ := earlyAction s h 1
  dsimp only
  rw [p,q,v,w,l,r]
  exact values s

theorem yesThen (s : Room) (h : ∀ j, held (context89 s.2 j)) (k : Fin 2) :
    payYes (spun s k) ∧ (payYes (lateRoom s k) ↔ k = 1) := by
  obtain ⟨_,a,b,c,d,_⟩ := cuts s h
  unfold payYes
  rw [← (earlyAction s h k).1]
  fin_cases k
  · simp [a,c]
  · simp [b,d]

/-- The same score does not carry its own next-step action. -/
theorem noUpdate (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    ¬ ∃ f : ℤ → ℤ, ∀ k, f (dot (joint (earlyRoom s k).2)) = dot (joint (lateRoom s k).2) := by
  rintro ⟨f,p⟩
  obtain ⟨_,a,b,c,d,_⟩ := cuts s h
  have v := p 0
  have w := p 1
  rw [a,c] at v
  rw [b,d] at w
  omega

end Seeker.Self232
