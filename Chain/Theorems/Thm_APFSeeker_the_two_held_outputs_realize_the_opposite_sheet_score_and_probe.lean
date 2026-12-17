/-
APF Foundation Ledger — private research, Seeker 222
name: APFSeeker_the_two_held_outputs_realize_the_opposite_sheet_score_and_probe
title: The actual ring knock acts on its own factor and one fixed wire tests the second sheet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Knock132, Sib 546 and 548, original B06 marks.
statement: The actual ring knock acts on its own factor and one fixed wire tests the second sheet. Two held factors of one room. No independent owner identification.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_which_reference_scores_share_the_turn_and_which_reverse

set_option autoImplicit false

namespace Seeker.Sheet222

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89)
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

theorem parts (m : Memory) (k : Fin 2) :
    num m k = ⟨APFMark.Inside.signZ ((context89 m k).2 3),
               APFMark.Inside.signZ ((context89 m k).2 7)⟩ := by
  obtain ⟨e,f⟩ := numN_parts (tallyN (family89 m)) k
  unfold num
  ext
  · rw [e]
    cases h : (context89 m k).2 3 <;> cases j : (context89 m k).2 7 <;>
      simp [family89,tallyN,waysN,h,j,APFMark.Inside.signZ]
  · rw [f]
    cases h : (context89 m k).2 3 <;> cases j : (context89 m k).2 7 <;>
      simp [family89,tallyN,waysN,h,j,APFMark.Inside.signZ]

theorem pairAction (m : Memory) (h : ∀ k, held (context89 m k)) :
    joint (afterMem 0 m) = knockFirst (joint m) ∧
    joint (afterMem 1 m) = knockSecond (joint m) := by
  obtain ⟨_,a,b⟩ := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h 0)
  obtain ⟨_,c,d⟩ := TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h 1)
  have neg (x : Bool) : APFMark.Inside.signZ (!x) = - APFMark.Inside.signZ x := by
    cases x <;> rfl
  simp only [joint,parts,contextAction]
  simp [knockAtCtx,a,b,c,d,neg,pairM,knockFirst,knockSecond]

theorem answer (m : Memory) (i : Fin 2) :
    value ((runWire twoModulators.dims watch m).1 i) = true ↔
      0 < scoreJM (joint m) ref := by
  rw [joint,parts,parts,(priceSign _ _ _ _).2]
  change _ ↔ (if value (m.2 13) = value (m.2 17) then
    value (m.2 8) = value (m.2 13) else value (m.2 4) = value (m.2 13))
  let eqb := fun a b : Bool => (!(a || b) || !(!a || !b))
  let p := eqb (value (m.2 13)) (value (m.2 17))
  change (!(!p || !(eqb (value (m.2 8)) (value (m.2 13)))) ||
    !(p || !(eqb (value (m.2 4)) (value (m.2 13))))) = true ↔ _
  dsimp [p,eqb]
  cases value (m.2 4) <;> cases value (m.2 8) <;> cases value (m.2 13) <;>
    cases value (m.2 17) <;> decide

theorem nonzero (m : Memory) :
    scoreJM (joint m) ref = 2 ∨ scoreJM (joint m) ref = -2 := by
  rw [joint,parts,parts]
  exact (priceSign _ _ _ _).1

theorem split (m : Memory) (h : ∀ k, held (context89 m k)) :
    productReading (joint (afterMem 0 m)) = productReading (joint (afterMem 1 m)) ∧
    (0 < scoreJM (joint (afterMem 0 m)) ref ↔ ¬ 0 < scoreJM (joint (afterMem 1 m)) ref) := by
  have nh := nonzero (afterMem 0 m)
  obtain ⟨a,b⟩ := pairAction m h
  rw [a] at nh
  rw [a,b]
  obtain ⟨_,opp,eq⟩ := otherSheet (joint m)
  exact ⟨eq,by omega⟩

theorem scanIff (s : Room) :
    (∃ z, Executes step scan s z) ↔ 0 < scoreJM (joint s.2) ref := by
  constructor
  · rintro ⟨z,y,hy,v,hv,_⟩
    have e := hy.2
    have g := hv.1
    subst y
    exact (answer s.2 0).mp g
  · intro h
    exact ⟨seen s,seen s,⟨trivial,rfl⟩,seen s,⟨(answer s.2 0).mpr h,rfl⟩,rfl⟩

theorem scanCost : charge scan ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators watch)) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost watch)
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

end Seeker.Sheet222
