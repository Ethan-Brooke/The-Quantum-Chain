/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_the_continuous_original_word_identifies_E4_and_returns_to_the_next_class
title: The continuous original trial identifies E4 and finishes in the ordinary next class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: OriginalRun, the paid start at phase zero, the held successor and the actual interrupted walk.
statement: For either launch one count serves all candidate predictions. The whole offer runs exactly for E4 in the original addresses and costs three epsilon on success. The complete finish has the ordinary successor profile and spent union.
-/
import Theorems.Thm_APFSeeker_a_continuous_checked_walk_runs_exactly_for_matching_predictions
import Theorems.Thm_APFSeeker_the_interrupted_trace_determines_every_source_without_an_arity_assumption
import Theorems.Thm_APFSeeker_wider_crosses_allow_a_second_eight_even_with_one_change_and_four_held_states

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


/-- The comparison is to the full B01 object of the next ordinary knock. -/
theorem returnClass (C : NNReal) (s : Room) (hp : atPhase 0 s 0) :
    cls C (endpoint s false rows) = cls C (after 0 s) := by
  obtain ⟨grid,listed,y,x⟩ := finalReading false (eight 0) s rows valid hp
  have second : context89 (after 0 s).2 1 = context89 s.2 1 := by
    change context89 (Knock132.afterMem 0 s.2) 1 = _
    rw [Knock132.contextAction]
    exact Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
  have first : context89 (after 0 s).2 0 = (true,eight 1) :=
    Prepare150.advance 0 s 0 hp
  have endFirst : context89 (endpoint s false rows).2 0 = (true,eight 1) := x
  have readings : ∀ i, context89 (endpoint s false rows).2 i = context89 (after 0 s).2 i := by
    intro i
    fin_cases i
    · exact endFirst.trans first.symm
    · exact y.trans second.symm
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  exact ⟨grid.trans (Knock132.gridFixed 0 s).symm,
    fun i => congrArg value (congrFun (listed.trans (Prepare150.ownAfter 0 s).symm) i),
    Profile186.cells _ _ readings⟩

theorem admission (C : NNReal) (hr : Respects C) (b : Bool) (s : Room)
    (hp : atPhase 0 s 0) (clean : s.2.1 0 = scratch) (prefixWord : LocalWord)
    (done : Complete C hr b prefixWord s) (w : Net 8) :
    charge (prefixWord.append (walk w false rows)) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,prefixWord.append (walk w false rows)⟩ ↔
      w = e4Net) := by
  have small := walkCost w false rows
  refine ⟨?_,?_⟩
  · rw [charge_append,done.2.2.2.1,Finset.union_eq_left.mpr small]
  · rw [done.2.2.2.2.2,Finset.union_eq_left.mpr small]
    have pay := Profile186.budget C hr b _ _ done
    constructor
    · rintro ⟨⟨t,go⟩,_⟩
      exact (allRows w).mp ((walkIff w false _ s t rows valid hp clean).mp go).1
    · intro eq
      exact ⟨⟨_,(walkIff w false _ s _ rows valid hp clean).mpr
        ⟨(allRows w).mpr eq,rfl⟩⟩,pay⟩

/-- A successful prediction restores each scanned cut. The 15 updates include
    interrupted inputs and the ending update. No setting word occurs in the walk. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let u := startLeg 0 n.val
      let z := endpoint s false rows
      HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b u s ∧
      Complete C hr b (u.append (walk e4Net false rows)) z ∧
      cls C z = cls C (after 0 s) ∧ residual C z = residual C (after 0 s) ∧
      (∀ w, charge (u.append (walk w false rows)) = keys ∧
        (InClass C gTwo (launch b) ⟨gTwo,u.append (walk w false rows)⟩ ↔ w = e4Net)) ∧
      (∀ w, InClass C gTwo (launch b) ⟨gTwo,u.append (walk w false rows)⟩ →
        ∀ i, (w i).card = 2) ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,u.append (walk Wide184.wide false rows)⟩ := by
  obtain ⟨n,h⟩ := Time185.original C hc hr 0
  refine ⟨n,?_⟩
  intro b
  let s := reached 0 n.val home
  have hp : atPhase 0 s 0 := (h b).2.1.1
  have clean := namedScratch 0 n.val
  have done := beforeTests C hc hr b 0 n.val
  have reading := finalReading false (eight 0) s rows valid hp
  have endTask := Series150.keepsTask C hr s _ reading.1
    (fun i => (congrArg value (congrFun reading.2.1 i)).trans (drawn 0 n.val i)) done.2.2.1
  have go := (walkIff e4Net false _ s (endpoint s false rows) rows valid hp clean).mpr
    ⟨(allRows e4Net).mpr rfl,rfl⟩
  have full := addRun C hr b _ _ _ _ done go (walkCost _ _ _) endTask
  have eq := returnClass C s hp
  have test := admission C hr b s hp clean _ done
  refine ⟨(h b).1,done,full,eq,Profile186.toSpent C _ _ eq,test,?_,?_⟩
  · intro w yes i
    rw [(test w).2.mp yes]
    exact pairCount i
  · intro yes
    have two := pairCount 0
    rw [← (test Wide184.wide).2.mp yes,Wide184.width.2] at two
    contradiction

end Seeker.Arity187
