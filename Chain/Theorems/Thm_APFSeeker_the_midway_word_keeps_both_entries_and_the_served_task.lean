/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_midway_word_keeps_both_entries_and_the_served_task
title: The original midway word keeps both book entries and the full task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word resource, native tick constructors, and Seeker 119 and 124 on presented book entries.
status: Book, resource and task identities on the original second-way clock.
statement: Native ticks keep the initial book. The midpoint and aligned closing making update their two entries and preserve the first-way entry, the pair record and the complete mark memory. The exact suffix resource is the two-key union.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOriginalMidwayWriteAndClosingRead
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room)
open Seeker.TickOrbit101 (clock tick)
open Seeker.Radius102 (test probeKey)
open Seeker.Return (satisfies)

namespace Seeker.Mid125

theorem price (q : V3) : charge (word q) = {key q,probeKey .first q} := by
  simp [word,out,back,finish,midpoint,charge,Word.append,Word.single,keptByFragments,keptFrag,tick,
    TiedGrid.kf,inlE,test,Record119.read,probeKey,key,entry,TickOrbit101.phase]

theorem homeBook (q : V3) (v : Room) :
    (atHome q v).1.1 = Function.update v.1.1 (entry q) true := rfl

theorem book (q : V3) (v : Room) : (result q v).1.1 =
    Function.update (Function.update v.1.1 (entry q) true) (Record119.entry q) true := rfl

theorem homePreviously (q : V3) (v : Room) :
    Record119.bit q (atHome q v) = Record119.bit q v := by
  change Function.update v.1.1 (entry q) true (Record119.entry q) = _
  exact Function.update_of_ne (by simp [entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt,TwoWays.axisOf]) ..

theorem recorded (q : V3) (v : Room) :
    (result q v).1.1 (entry q) = true ∧ Record119.bit q (result q v) = true := by
  constructor
  · rw [book,Function.update_of_ne (by simp [entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt,TwoWays.axisOf])]
    exact Function.update_self ..
  · exact Function.update_self ..

theorem firstRetained (p q : V3) (v : Room) :
    (result q v).1.1 (Close124.entry p true) = v.1.1 (Close124.entry p true) := by
  rw [book]
  simp [Close124.entry,entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt]

private theorem transport (C : NNReal) (hr : Respects C) (v w : Room) (met : satisfies C hr v)
    (pair : w.1.1 (TiedGrid.pairRec (0,0) site false) = v.1.1 (TiedGrid.pairRec (0,0) site false))
    (memory : w.2 = v.2) : satisfies C hr w := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val v = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change w.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [pair]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change APFMark.Inside.sideAt _ _ i w.2 = true
    rw [memory]
    exact ok

/-- The same underlying room at the phase-one cut and after the return to phase zero
satisfies every original carried task. Only the aligned cut is used as an original-clock endpoint. -/
theorem beforeClosing (C : NNReal) (hr : Respects C) (q : V3) (v : Room) (met : satisfies C hr v) :
    satisfies C hr (atMid q v) ∧ satisfies C hr (atHome q v) := by
  have midPair : (atMid q v).1.1 (TiedGrid.pairRec (0,0) site false) =
      v.1.1 (TiedGrid.pairRec (0,0) site false) := by
    rw [show (atMid q v).1.1 = (atHome q v).1.1 from rfl,homeBook]
    simp [TiedGrid.pairRec,entry,TiedGrid.wayRec]
  exact ⟨transport C hr v (atMid q v) met midPair rfl,transport C hr v (atHome q v) met midPair rfl⟩

theorem served (C : NNReal) (hr : Respects C) (q : V3) (v : Room) (met : satisfies C hr v) :
    satisfies C hr (result q v) := by
  apply transport C hr v (result q v) met _ rfl
  rw [book]
  simp [entry,Record119.entry,TiedGrid.wayRec,TiedGrid.pairRec]

theorem memory (q : V3) (v : Room) : (atMid q v).2 = v.2 ∧
    (atHome q v).2 = v.2 ∧ (result q v).2 = v.2 := ⟨rfl,rfl,rfl⟩

end Seeker.Mid125
