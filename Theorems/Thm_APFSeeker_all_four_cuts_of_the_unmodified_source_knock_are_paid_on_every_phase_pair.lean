/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_all_four_cuts_of_the_unmodified_source_knock_are_paid_on_every_phase_pair
title: The four consecutive cuts are reached on the unchanged source at every pair of phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The four consecutive cuts are reached on the unchanged source at every pair of phases. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheLiveSignAndFourGatesOfAnUnfinishedTurn

set_option autoImplicit false

namespace Seeker.Raw287

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r : Stage} {p q : Fin 4}

theorem initial (h : served C hr b w s (p,q)) :
    atCut C hr b (earlier w) (begun s) (play withdraw (held p)) (held q) := by
  have e : Executes step opening s (begun s) := ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have c : charge opening ⊆ keys := by
    change keptFrag _ _ _ (Split150.feedback 0) ∪ (keptFrag _ _ _ (tick 0) ∪ ∅) ⊆ keys
    rw [Split150.keptFeedback,Split150.keptTick,Finset.empty_union,Finset.union_empty,
      ← Knock132.nativeCharge]
    exact Knock132.nativeCost 0
  have lit : ∀ i, value ((begun s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (begun s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have a : context89 s.2 0 = held p := h.2.2.1
    rw [begun,Split150.tickReading,Split150.feedbackReading,a]
    rfl
  · have a : context89 (begun s).2 1 = context89 s.2 1 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact a.trans h.2.2.2


theorem advanceBy (k : Fin 4) (h : atCut C hr b w s r (held q)) :
    atCut C hr b (w.append (program (waits k))) (finish (waits k) s) (play (waits k) r) (held q) := by
  obtain ⟨e,c,g,f,j,l⟩ := many (waits k) s (h.2.1 0)
  have cheap : charge (program (waits k)) ⊆ keys := by rw [c]; exact Finset.empty_subset _
  have lit : ∀ i, value ((finish (waits k) s).2.1 i) = true := by rw [f]; exact h.2.1
  have task := Series150.keepsTask C hr s (finish (waits k) s) g lit h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 e cheap task,lit,
    l.trans (congrArg (play (waits k)) h.2.2.1), j.trans h.2.2.2⟩


theorem reach (h : served C hr b w s (p,q)) (k : Fin 4) :
    atCut C hr b (path w k) (place s k) (sample p k) (held q) :=
  advanceBy k (initial h)

theorem atEnd (s : Room) : place s 3 = after 0 s :=
  exactReturn s

end Seeker.Raw287
