/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_five_class_contact_and_its_inverse_preserve_the_whole_served_history
title: The fixed contact and its undo retain the full family and exactly the original paid union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The fixed contact and its undo retain the full family and exactly the original paid union. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_contact_exchanges_two_paid_classes_and_fixes_the_other_three

set_option autoImplicit false

namespace Seeker.Persistence307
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

theorem budget {C : NNReal} (hc : 1 ≤ C) (hr : Respects C) {s z : Room} {w : LocalWord}
    (run : Executes step w s z) (task : satisfies C hr z) (cost : charge w = keys) :
    paid C hr s w z := by
  have fits : calibration gTwo (charge w) ≤ cap C gTwo := by
    rw [cost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨run,⟨⟨z,run⟩,fits⟩,task,cost,Service097.priced97 w cost,?_⟩
  intro h q
  have price : charge (w.append q) = keys ∪ resource gTwo ⟨h,q⟩ :=
    (charge_append w q).trans (congrArg (fun k => k ∪ charge q) cost)
  constructor
  · rintro ⟨⟨y,hist⟩,bound⟩
    obtain ⟨p,pre,post⟩ := (executes_append step _ _ _ _).1 hist
    have eq := (Pair083.reached83 _ pre).symm.trans (Pair083.reached83 _ run)
    subst p
    exact ⟨⟨y,post⟩,by change calibration gTwo (charge _) ≤ cap C gTwo at bound; rwa [price] at bound⟩
  · rintro ⟨⟨y,post⟩,bound⟩
    exact ⟨⟨y,(executes_append step _ _ _ _).2 ⟨_,run,post⟩⟩,
      by change calibration gTwo (charge _) ≤ cap C gTwo; rwa [price]⟩

theorem extend {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {s z : Room} {w : LocalWord}
    (startPaid : paid C hr s w z) :
    paid C hr s (w.append pulse) (contact z) := by
  have run : Executes step pulse z (contact z) := runOne wire z
  apply budget hc hr ((executes_append step _ _ _ _).2 ⟨_,startPaid.1,run⟩)
  · intro t ht
    have ok := startPaid.2.2.1 t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ht
    change j.val (contact z) = true
    rw [a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
      gTwo pulse z _ free run j.val j.property]
    exact ok
  · rw [charge_append,startPaid.2.2.2.1,free,Finset.union_empty]

end Seeker.Persistence307
