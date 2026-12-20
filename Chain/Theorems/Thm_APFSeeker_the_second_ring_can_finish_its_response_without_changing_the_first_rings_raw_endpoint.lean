/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_the_second_ring_can_finish_its_response_without_changing_the_first_rings_raw_endpoint
title: A fixed contact followed by ordinary updates preserves the literal source endpoint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A fixed contact followed by ordinary updates preserves the literal source endpoint. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_native_tick_and_the_three_remaining_updates_have_the_exact_knock_endpoint
import Theorems.Thm_APFSeeker_one_native_contact_moves_only_the_second_sign_when_the_first_response_is_live

set_option autoImplicit false

namespace Seeker.Raw286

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
open Seeker.Response284

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r q : Stage} {p : Fin 4}

theorem loaded (h : atCut C hr b w s r q) :
    atCut C hr b (w.append contact) (touch s) r (load r q) := by
  have e : Executes step contact s (touch s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have c : charge contact ⊆ keys := by rw [noKey]; exact Finset.empty_subset _
  have lit : ∀ i, value ((touch s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (touch s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have x : context89 (touch s).2 0 = context89 s.2 0 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact x.trans h.2.2.1
  · rw [register s (h.2.1 1),h.2.2.1,h.2.2.2]

theorem turnsOther (h : atCut C hr b w s r q) :
    atCut C hr b (w.append four) (turn s) r (finishOther q) := by
  have e : Executes step four s (turn s) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have c : charge four ⊆ keys := by
    change keptFrag _ _ _ (tick 1) ∪ (keptFrag _ _ _ (tick 1) ∪
      (keptFrag _ _ _ (tick 1) ∪ (keptFrag _ _ _ (tick 1) ∪ ∅))) ⊆ keys
    rw [Split150.keptTick,Finset.empty_union,Finset.empty_union,Finset.empty_union,
      Finset.empty_union]
    exact Finset.empty_subset _
  have lit : ∀ i, value ((turn s).2.1 i) = true := by
    intro i
    fin_cases i <;> exact h.2.1 _
  have task := Series150.keepsTask C hr s (turn s) rfl lit h.1.2.2.1
  refine ⟨addRun C hr b _ _ _ _ h.1 e c task,lit,?_,?_⟩
  · have x : context89 (turn s).2 0 = context89 s.2 0 := by
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    exact x.trans h.2.2.1
  · simp only [turn,Split150.tickReading,h.2.2.2]
    rfl

theorem receiving (h : atCut C hr b w s r q) :
    atCut C hr b (w.append remember) (saved s) (play waitThree r) (finishOther (load r q)) := by
  rw [remember,← Word.append_assoc,← Word.append_assoc]
  exact turnsOther (waiting (loaded h))

open APFMark.Inside (firstOf)

theorem intact (s : Room) :
    firstOf (saved s).2 = firstOf (rest s).2 ∧ (saved s).1 = s.1 := by
  refine ⟨Prod.ext ?_ ?_, rfl⟩
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i <;> rfl

end Seeker.Raw286
