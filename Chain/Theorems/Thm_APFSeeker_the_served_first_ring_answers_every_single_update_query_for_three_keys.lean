/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_the_served_first_ring_answers_every_single_update_query_for_three_keys
title: The original receiver executes every one-step setting and test on three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The setting law of pass 186, installed Split150.tick, the B01 class of the launch and the actual cell read.
statement: Keep the second ring reading fixed. Before and after one update the mark answers come from original words. All successful words retain the full service task and price, including future union guards.
-/
import Definitions.Def_APFSeeker_TheInputsTestedOneAtATimeOnTheOriginalServedRing

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


/-- The native tick does not touch the grid or either of the two listed marks. -/
theorem task (C : NNReal) (hr : Respects C) (s : Room)
    (before : satisfies C hr s) (own : ∀ i, value (s.2.1 i) = true) :
    satisfies C hr (act (tick 0) s) := by
  have listed : (act (tick 0) s).2.1 = s.2.1 := by funext i; fin_cases i <;> rfl
  have grid : (act (tick 0) s).1 = s.1 := rfl
  intro t ht
  have old := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at old
  change d.val (act (tick 0) s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact (congrArg (APFPaper6.TiedGrid.readSide gTwo.1 (.inr (TicksBeforePair.site,false))) grid).trans old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change APFMark.Inside.sideAt _ _ i (act (tick 0) s).2 = true
    unfold APFMark.Inside.sideAt
    have paid := (congrArg value (congrFun listed i)).trans (own i)
    simp only [paid,Bool.true_or]

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) (x : Gates) (y : Ring) :
    let z := act (tick 0) (loaded a x y)
    HeldGrid138.OriginalRun C hr b 0 ∧
    Complete C hr b (load a x y) (loaded a x y) ∧
    Complete C hr b (once a x y) z ∧
    context89 z.2 1 = y ∧ context89 z.2 0 = (a,eightStep a x) ∧
    ∀ i, (accepts C b (load a x y) i ↔ x i = true) ∧
      (accepts C b (once a x y) i ↔ eightStep a x i = true) ∧
      (x i = true → Complete C hr b (offer (load a x y) i).2 (loaded a x y)) ∧
      (eightStep a x i = true → Complete C hr b (offer (once a x y) i).2 z) ∧
      charge (offer (load a x y) i).2 = keys ∧ charge (offer (once a x y) i).2 = keys := by
  obtain ⟨orig,all⟩ := Profile186.settings C hc hr b a y
  obtain ⟨done,first,second,old⟩ := all x
  have empty : charge (Word.single (tick 0)) ⊆ keys := by
    change keptFrag _ _ _ (tick 0) ∪ ∅ ⊆ _
    rw [Split150.keptTick,Finset.empty_union]
    exact Finset.empty_subset _
  have go : Executes step (.single (tick 0)) (loaded a x y) (act (tick 0) (loaded a x y)) :=
    ⟨_,⟨trivial,rfl⟩,rfl⟩
  have full := addRun C hr b _ _ _ _ done go empty (task C hr (loaded a x y) done.2.2.1 (fun _ => rfl))
  have read : context89 (act (tick 0) (loaded a x y)).2 0 = (a,eightStep a x) := by
    rw [Split150.tickReading,show context89 (loaded a x y).2 0 = (a,x) from first]
  refine ⟨orig,done,full,(Profile186.other _ 0 1 (by decide)).trans second,read,?_⟩
  intro i
  obtain ⟨yes,keeps,cost⟩ := Cells151.completeRead C hr b _ _ full (.inr (j 0 i))
  have gate : Cells151.bit (act (tick 0) (loaded a x y)) (.inr (j 0 i)) = eightStep a x i :=
    (Timed150.rawGate 0 i _).trans (congrFun (congrArg Prod.snd read) i)
  rw [gate] at yes keeps
  exact ⟨(Profile186.reads C _ _).trans (old i).1,(Profile186.reads C _ _).trans yes,
    (old i).2.1,keeps,(old i).2.2,cost⟩

end Seeker.Arity187
