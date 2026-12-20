/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_interior_exchange_is_a_free_involution_on_raw_rooms_and_changes_two_of_the_five_finishes
title: One zero-key wire exchanges two canonical finishes and reverses on literal rooms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: One zero-key wire exchanges two canonical finishes and reverses on literal rooms. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThePresentationsOfTheFiveRoomsAndTheExchangeOfCellsThirteenAndSeventeen

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

theorem effect (s : Room) : push exchange s = moved s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl

theorem free : charge move = ∅ := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators exchange)).map (inrE gTwo) ∪ ∅ = ∅
  rw [Finset.union_empty]
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators exchange) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [APFMark.Words.keptFrag] at hi
    obtain ⟨_,_,ok,s,ne⟩ := Finset.mem_filter.mp hi
    have eq : ∀ j : Fin 2, sideAt twoModulators.dims twoModulators.content j
        (runWire twoModulators.dims exchange s) = sideAt twoModulators.dims twoModulators.content j s := by
      intro j
      fin_cases j <;> rfl
    exact ne (eq ⟨i.val,ok⟩)
  rw [h,Finset.map_empty]

theorem undo (s : Room) : moved (moved s) = s := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  fin_cases j <;> rfl

theorem action (r : Setting) : moved (room r) = room (swap r) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext j
    change Fin 18 at j
    change (flatFinish (packed97 r.1 r.2)).2.2 (slot j) =
      (flatFinish (packed97 (swap r).1 (swap r).2)).2.2 j
    rw [Service097.off97,Service097.off97]
    fin_cases j <;> rfl

theorem reaches (r : Setting) : Executes step move (room r) (room (swap r)) := by
  rw [← action,← effect]
  exact runOne exchange _

theorem different : room ((false,false),(true,false)) ≠
    room (swap ((false,false),(true,false))) := by
  intro e
  have h := (Original097.boundary97 _ _ _ _).2.mp e
  unfold joint97 at h
  rw [Groups097.phaseClass97] at h
  exact (by decide +kernel : ¬ (group97 (false,false) = group97 (false,false) ∧
    (group97 (false,false) = false ∨ (true,false) = (false,true)))) h

end Seeker.Receiver311
