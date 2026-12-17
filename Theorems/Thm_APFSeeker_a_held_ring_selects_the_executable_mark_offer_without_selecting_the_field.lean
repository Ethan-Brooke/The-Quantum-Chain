/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_a_held_ring_selects_the_executable_mark_offer_without_selecting_the_field
title: The held sign controls its positive test and the two tests keep only the old keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The held sign controls its positive test and the two tests keep only the old keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoComplementaryMarkTestsAtThePaidLaunch

set_option autoImplicit false

namespace Seeker.Switch226

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire runWire twoModulators)
open Seeker.Knock132 (after afterMem nativeWord)
open Seeker.Homes223 (base setup ready full)
open Seeker.Held094 (memory94)
open Seeker.Dispatch (keys Room)
open Seeker.Domain089 (context89)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Relative225 (prepare source get seven put move)

open APFPaper5.K1.SideAndRing (held)

theorem sign (k : Fin 2) :
    (∀ j, held (context89 (placed k).2 j)) ∧
    (context89 (placed k).2 0).2 3 = selected k := by
  refine ⟨Knock132.heldAfter k _ Homes223.baseHeld,?_⟩
  change (context89 (afterMem k (memory94 base base)) 0).2 3 = _
  rw [Knock132.contextAction]
  fin_cases k <;> decide +kernel

theorem sensed (s : Room) (d : Bool) (i : Fin 2) :
    value ((observe s d).2.1 i) = true ↔ (context89 s.2 0).2 3 = d := by
  cases d
  · change (!value (s.2.2 4)) = true ↔ value (s.2.2 4) = false
    simp
  · rfl

theorem gateRun (k : Fin 2) (d : Bool) (y : Room) :
    Executes step (gate d) (placed k) y ↔ selected k = d ∧ y = observe (placed k) d := by
  rw [← (sign k).2,← sensed (placed k) d 0]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,rfl⟩

theorem gateCost (d : Bool) : charge (gate d) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators (sense d))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost (sense d))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

end Seeker.Switch226
