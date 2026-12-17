/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_a_symmetric_read_of_the_two_copies_and_their_actual_native_actions
title: The same nine interior forms feed both rings and a symmetric wire reads their nonnegative overlap
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: The same nine interior forms feed both rings and a symmetric wire reads their nonnegative overlap.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_OneHeldSourceAtBothSlotsAndOneSymmetricOffer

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

open APFMark.Inside (drawCell signZ)

theorem copied (s : Room) :
    (∀ i : Fin 9, (firstOf (twins s).2).2 i = (firstOf s.2).2 i ∧
      (secondOf (twins s).2).2 i = (firstOf s.2).2 i) ∧
    (∀ j, context89 (twins s).2 j = context89 s.2 0) ∧ drawn (twins s) := by
  have a (i : Fin 9) : (firstOf (twins s).2).2 i = (firstOf s.2).2 i ∧
      (secondOf (twins s).2).2 i = (firstOf s.2).2 i := by
    fin_cases i <;> exact ⟨rfl,rfl⟩
  have p := funext fun i => (a i).1
  have q := funext fun i => (a i).2
  refine ⟨a,?_,fun _ => rfl⟩
  intro j
  fin_cases j
  · change readsCell (firstOf (twins s).2) = readsCell (firstOf s.2)
    unfold readsCell
    rw [p]
  · change readsCell (secondOf (twins s).2) = readsCell (firstOf s.2)
    unfold readsCell
    rw [q]

theorem blind (A : JointM) : dot A.transpose = dot A := rfl

theorem answerHere (s : Room) (i : Fin 2) :
    value ((readAt s).2.1 i) = true ↔ payYes s := by
  unfold payYes
  rw [joint,parts,parts]
  let eqb := fun x y : Bool => (!(x || y) || !(!x || !y))
  change (eqb (value (s.2.2 4)) (value (s.2.2 13)) ||
          eqb (value (s.2.2 8)) (value (s.2.2 17))) = true ↔
      0 ≤ signZ (value (s.2.2 4)) * signZ (value (s.2.2 13)) +
          signZ (value (s.2.2 8)) * signZ (value (s.2.2 17))
  cases value (s.2.2 4) <;> cases value (s.2.2 8) <;>
    cases value (s.2.2 13) <;> cases value (s.2.2 17) <;> decide

theorem kept (s : Room) : (readAt s).1 = s.1 ∧ (readAt s).2.2 = s.2.2 ∧
    context89 (readAt s).2 = context89 s.2 ∧ joint (readAt s).2 = joint s.2 := by
  have e : (readAt s).2.2 = s.2.2 := by
    funext i
    fin_cases i <;> rfl
  have h : context89 (readAt s).2 = context89 s.2 := by
    unfold context89 readsCell firstOf secondOf
    rw [e]
  refine ⟨rfl,e,h,?_⟩
  simp only [joint,parts,h]

theorem runsIff (s z : Room) :
    Executes step probe s z ↔ payYes s ∧ z = readAt s := by
  constructor
  · rintro ⟨y,hy,t,ht,h⟩
    have e := hy.2
    subst y
    change t = z at h
    subst z
    exact ⟨(answerHere s 0).mp ht.1,ht.2⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨readAt s,⟨trivial,rfl⟩,readAt s,⟨(answerHere s 0).mpr ok,rfl⟩,rfl⟩

theorem probeCosts : charge prepare ⊆ keys ∧ charge probe ⊆ keys := by
  constructor
  · change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators duplicate)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost duplicate
  · change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators compareSigns)) ∪
      ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]
    apply Finset.union_subset (Dispatch.wireCost compareSigns)
    intro v hv
    obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
    exact (Finset.notMem_empty i hi).elim

end Seeker.Self232
