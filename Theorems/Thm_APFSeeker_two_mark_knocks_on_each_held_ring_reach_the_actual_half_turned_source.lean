/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_two_mark_knocks_on_each_held_ring_reach_the_actual_half_turned_source
title: Four ordinary mark wires realize the simultaneous half-turn on the two source readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: Four ordinary mark wires realize the simultaneous half-turn on the two source readings. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoOrdinaryKnocksAtEachOfTheTwoHeldPlacesAndOneFixedReadout
import Theorems.Thm_APFSeeker_the_same_reversible_wire_turns_both_complete_canonical_inputs_and_held_outputs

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

open APFMark.Inside APFMark.Wired

theorem doubleRun (G : APFPaper6.TiedGrid.St) (m : Memory) :
    Executes step double (G,m) (G,both m) := by
  have eq : runWire _ knockFirstWire (runWire _ knockSecondWire m) = both m := by
    rw [(each_knock_is_one_wire_of_the_context_of_two m).2]
    exact (each_knock_is_one_wire_of_the_context_of_two _).1
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,Prod.ext rfl eq⟩

theorem actualRun (G : APFPaper6.TiedGrid.St) (m : Memory) (t : Bool) :
    Executes step (shift t) (G,m) (G,acted t m) ∧ charge (shift t) ⊆ keys := by
  cases t
  · exact ⟨rfl,Finset.empty_subset _⟩
  · have cost : charge double ⊆ keys := by
      change keptFrag gTwo gTwo gTwo (wire97 _) ∪ (keptFrag gTwo gTwo gTwo (wire97 _) ∪ ∅) ⊆ keys
      rw [Finset.union_empty]
      exact Finset.union_subset (Seeker.Dispatch.wireCost _) (Seeker.Dispatch.wireCost _)
    refine ⟨(executes_append step double double _ _).mpr ⟨_,doubleRun G m,doubleRun G (both m)⟩,?_⟩
    change charge (double.append double) ⊆ keys
    rw [charge_append]
    exact Finset.union_subset cost cost

theorem parts (m : Memory) :
    firstOf (both m) = knockIn cellIn (firstOf m) ∧
      secondOf (both m) = knockIn cellIn (secondOf m) := by
  have l := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part (knockSecond m)
  have r := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part m
  exact ⟨l.1.trans (congrArg (knockIn cellIn) r.2),l.2.trans r.1⟩

theorem observedTurn (x y : D) (t : Bool) :
    readsCell (firstOf (feed x y t)) = state (turn t x) ∧
      readsCell (secondOf (feed x y t)) = state (turn t y) := by
  have h := Held094.decode94 (state x) (state y)
  cases t
  · exact h
  · change readsCell (firstOf (both (both (memory94 (state x) (state y))))) = state (rev x) ∧
      readsCell (secondOf (both (both (memory94 (state x) (state y))))) = state (rev y)
    rw [(parts _).1,(parts _).1,(parts _).2,(parts _).2]
    simp only [a_knock_given_the_cell_reads_as_the_archives_knock,h.1,h.2]
    exact ⟨(onRing x).2.1,(onRing y).2.1⟩

theorem actualSource (G : APFPaper6.TiedGrid.St) (x y : D) (t : Bool) (z : Room) :
    HeldEnd097.sourceFamily97 ((G,feed x y t),z) = testedAt97 (turn t x) (turn t y) := by
  have h := observedTurn x y t
  change testedAt97 (RingTest.readD (readsCell (firstOf (feed x y t))))
    (RingTest.readD (readsCell (secondOf (feed x y t)))) = _
  rw [h.1,h.2,(RingTest.stateFacts _).2.1,(RingTest.stateFacts _).2.1]

end Seeker.Persistence309
