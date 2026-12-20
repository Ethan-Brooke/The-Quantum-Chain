/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_relative_sign_wire_tests_the_two_cross_products_using_only_the_original_keys
title: The fixed native wire sees precisely unequal cross products and keeps only old keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The fixed native wire sees precisely unequal cross products and keeps only old keys. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReceiverDirectionAndItsFixedTwoRingQuestion

set_option autoImplicit false

namespace Seeker.Odds313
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
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

theorem reads (s : Room) (u : Pattern) :
    bitAt s (question u) = differs u (patternOf s) := by
  have li (b : Bool) : bitAt s (literal b) = b := by cases b <;> rfl
  let a := bitAt s (.var 6)
  let b := bitAt s (.var 10)
  let c := bitAt s (.var 15)
  let d := bitAt s (.var 19)
  have eq : patternOf s = ((a,b),(c,d)) := rfl
  rw [eq]
  simp only [question,mux,li]
  unfold a b c d
  cases bitAt s (.var 6) <;> cases bitAt s (.var 10) <;>
    cases bitAt s (.var 15) <;> cases bitAt s (.var 19) <;> rfl

theorem debit (u : Pattern) : charge (detector u) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (detectorWire u))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (detectorWire u))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

theorem executes (s : Room) (u : Pattern) :
    (∃ z, Executes step (detector u) s z) ↔ differs u (patternOf s) = true := by
  rw [← reads]
  constructor
  · rintro ⟨_,y,⟨_,rfl⟩,_,h,_⟩
    exact h.1
  · intro yes
    exact ⟨detected u s,detected u s,⟨trivial,rfl⟩,detected u s,⟨yes,rfl⟩,rfl⟩

theorem intact (s : Room) (u : Pattern) (onSide : drawn s)
    (yes : differs u (patternOf s) = true) :
    Executes step (detector u) s (detected u s) ∧
      ReturnTest.agrees (g := gTwo) (detected u s) s := by
  rw [← reads] at yes
  refine ⟨⟨detected u s,⟨trivial,rfl⟩,detected u s,⟨yes,rfl⟩,rfl⟩,rfl,?_,?_⟩
  · intro i
    exact yes.trans (onSide i).symm
  · exact fun j => congrArg value
      (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j)

end Seeker.Odds313
