/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_same_fixed_two_guard_word_selects_the_two_output_rings_on_each_held_setting
title: The paired routing reads the two fixed input gates and admits exactly the matching offer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The paired routing reads the two fixed input gates and admits exactly the matching offer. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoE4HalvesAndTheirTwoHeldOutputRings

set_option autoImplicit false

namespace Seeker.Persistence309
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
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFMark.Inside

theorem guardOne (G : APFPaper6.TiedGrid.St) (x y : D) (g : Bool) :
    runs readGuard97 (act (wire97 (guardWire97 g)) (G,canonical97 x y)) ↔ g = group97 x := by
  change value (drawCell _ (canonical97 x y) (if g then .var 2 else .cross (.var 2))) = true ↔ _
  obtain ⟨i,j⟩ := x
  cases g <;> cases i <;> cases j <;> decide +revert

theorem guardTwo (G : APFPaper6.TiedGrid.St) (x y : D) (g h : Bool) :
    runs readGuard97 (act (wire97 (guardSecond h))
      (act (wire97 (guardWire97 g)) (G,canonical97 x y))) ↔ h = group97 y := by
  change value (drawCell _ (runWire _ (guardWire97 g) (canonical97 x y))
    (if h then .var 11 else .cross (.var 11))) = true ↔ _
  obtain ⟨i,j⟩ := y
  cases h <;> cases i <;> cases j <;> decide +revert

theorem routed (g h : Bool) (m : Memory) :
    runWire _ (send g h) (runWire _ (guardSecond h) (runWire _ (guardWire97 g) m)) =
    (fun _ => marked,fun j => m.2 (sourceCell g h j)) := by
  refine Prod.ext rfl ?_
  funext j
  change drawCell _ (runWire _ (guardSecond h) (runWire _ (guardWire97 g) m))
    (.var (2+(sourceCell g h j).val)) = m.2 (sourceCell g h j)
  generalize sourceCell g h j = k
  fin_cases k <;> rfl

private theorem readIndex (i j : D) (z : Fin 18) :
    bits94 (state i) (state j) (sourceCell (group97 i) (group97 j) z) =
      bits94 (state (pair i j).1) (state (pair i j).2) z := by
  exact (by decide +kernel : ∀ x y : D, ∀ k : Fin 18,
    bits94 (state x) (state y) (sourceCell (group97 x) (group97 y) k) =
      bits94 (state (pair x y).1) (state (pair x y).2) k) i j z

theorem packed (G : APFPaper6.TiedGrid.St) (x y : D) :
    act (wire97 (send (group97 x) (group97 y))) (act (wire97 (guardSecond (group97 y)))
      (act (wire97 (guardWire97 (group97 x))) (G,canonical97 x y))) = (G,output x y) := by
  refine Prod.ext rfl ((routed _ _ _).trans ?_)
  exact Prod.ext rfl (funext fun j => congrArg normal (readIndex x y j))

theorem fixed (G : APFPaper6.TiedGrid.St) (x y : D) (g h : Bool) (z : Room) :
    Executes step (readOut g h) (G,canonical97 x y) z ↔
      g = group97 x ∧ h = group97 y ∧ z = (G,output x y) := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨one,rfl⟩,_,⟨_,rfl⟩,_,⟨two,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    have u := (guardOne G x y g).mp one
    have v := (guardTwo G x y g h).mp two
    subst g h
    exact ⟨rfl,rfl,packed G x y⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(guardOne _ _ _ _).mpr rfl,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨(guardTwo G x y (group97 x) (group97 y)).mpr rfl,rfl⟩,_,⟨trivial,rfl⟩,packed G x y⟩

theorem outputCharge (g h : Bool) : charge (readOut g h) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (wire97 _) ∪ (∅ ∪
    (keptFrag gTwo gTwo gTwo (wire97 _) ∪ (∅ ∪
      (keptFrag gTwo gTwo gTwo (wire97 _) ∪ ∅)))) ⊆ keys
  rw [Finset.union_empty,Finset.empty_union,Finset.empty_union]
  exact Finset.union_subset (Seeker.Dispatch.wireCost _)
    (Finset.union_subset (Seeker.Dispatch.wireCost _) (Seeker.Dispatch.wireCost _))

end Seeker.Persistence309
