/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_cancelled_sector_has_one_successful_sign_offer_and_it_costs_no_new_key
title: On the cancelled sector the second gate admits precisely its matching sign offer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: On the cancelled sector the second gate admits precisely its matching sign offer. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_APairedSignFromTheTwoActualMembersBeforeTheOriginalWrite

set_option autoImplicit false

namespace Seeker.Persistence308
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)

open APFMark.Inside

private theorem firstRead (G : APFPaper6.TiedGrid.St) (x y : D) :
    runs readGuard97 (act (wire97 (guardWire97 false)) (G,canonical97 x y)) ↔
      group97 x = false := by
  change value (drawCell _ (canonical97 x y) (.cross (.var 2))) = true ↔ _
  obtain ⟨i,j⟩ := x
  cases i <;> cases j <;> decide +revert

private theorem secondRead (G : APFPaper6.TiedGrid.St) (x y : D) (g : Bool) :
    runs readGuard97 (act (wire97 (guardSecond g))
      (act (wire97 (guardWire97 false)) (G,canonical97 x y))) ↔ g = group97 y := by
  change value (drawCell _ (runWire _ (guardWire97 false) (canonical97 x y))
    (if g then .var 11 else .cross (.var 11))) = true ↔ _
  obtain ⟨i,j⟩ := y
  cases g <;> cases i <;> cases j <;> decide +revert

private theorem written (G : APFPaper6.TiedGrid.St) (x y : D) (hx : group97 x = false) :
    act (wire97 (copySign (group97 y))) (act (wire97 (guardSecond (group97 y)))
      (act (wire97 (guardWire97 false)) (G,canonical97 x y))) = (G,relationMemory x y) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change drawCell _ (runWire _ (guardSecond (group97 y)) (runWire _ (guardWire97 false)
    (canonical97 x y))) ((copySign (group97 y)).2 j) = _
  by_cases e : j = 13
  · subst j
    unfold relationMemory relationCode
    rw [if_neg (by simp [hx])]
    unfold extra
    cases group97 y <;> obtain ⟨i,k⟩ := x <;> cases i <;> cases k <;> rfl
  · simp [copySign,e,relationMemory,relationCode,hx,raw97,normal,drawCell]

theorem offerRuns (G : APFPaper6.TiedGrid.St) (x y : D) (g : Bool) (z : Room) :
    Executes step (offer g) (G,canonical97 x y) z ↔
      group97 x = false ∧ g = group97 y ∧ z = (G,relationMemory x y) := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨one,rfl⟩,_,⟨_,rfl⟩,_,⟨two,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    have h := (firstRead G x y).mp one
    have k := (secondRead G x y g).mp two
    subst g
    exact ⟨h,rfl,written _ _ _ h⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(firstRead _ _ _).mpr h,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨(secondRead _ _ _ _).mpr rfl,rfl⟩,_,⟨trivial,rfl⟩,written _ _ _ h⟩

theorem offerCost (g : Bool) : charge (offer g) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (wire97 _) ∪ (∅ ∪
    (keptFrag gTwo gTwo gTwo (wire97 _) ∪ (∅ ∪
      (keptFrag gTwo gTwo gTwo (wire97 _) ∪ ∅)))) ⊆ keys
  rw [Finset.union_empty,Finset.empty_union,Finset.empty_union]
  exact Finset.union_subset (Seeker.Dispatch.wireCost _)
    (Finset.union_subset (Seeker.Dispatch.wireCost _) (Seeker.Dispatch.wireCost _))

end Seeker.Persistence308
