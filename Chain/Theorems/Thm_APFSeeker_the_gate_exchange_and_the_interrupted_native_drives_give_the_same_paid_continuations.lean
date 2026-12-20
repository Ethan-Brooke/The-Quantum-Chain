/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_gate_exchange_and_the_interrupted_native_drives_give_the_same_paid_continuations
title: The literal exchange and the driven return have the same held action and paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The literal exchange and the driven return have the same held action and paid futures. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_gate_exchange_has_no_key_restores_every_raw_room_and_fixes_the_original_source
import Theorems.Thm_APFSeeker_the_gate_content_exchange_reflects_both_held_readings_and_respects_the_twin
import Theorems.Thm_APFSeeker_the_uniform_return_commutes_with_two_knocks_and_fails_the_fixed_test_for_one

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem insideComplete (h : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true) :
    Complete C hr b (w.append insideWord) (insideEnd s) := by
  have cheap : charge insideWord ⊆ keys := by rw [noKey]; exact Finset.empty_subset _
  exact addRun C hr b _ _ _ _ h (insideRuns s) cheap
    (Series150.keepsTask C hr s (insideEnd s) rfl lit h.2.2.1)

theorem insidePaid (h : served C hr b w s a) :
    served C hr b (w.append insideWord) (insideEnd s) (reversePair a) := by
  refine ⟨insideComplete h.1 h.2.1,h.2.1,?_,?_⟩
  · exact (onRing s 0).trans ((congrArg (reorder exchangeGate) h.2.2.1).trans (exchangeHeld a.1))
  · exact (onRing s 1).trans ((congrArg (reorder exchangeGate) h.2.2.2).trans (exchangeHeld a.2))

theorem sameEffect (h : served C hr b w s a) :
    joined C hr b (w.append uniformWord) (w.append insideWord) (uniformEnd s) (insideEnd s) :=
  Own281.samePhase (uniform h).1 (insidePaid h) (uniform h).2

theorem trueInverse (h : served C hr b w s a) :
    served C hr b ((w.append insideWord).append insideWord) s a := by
  have e := insidePaid (insidePaid h)
  rw [undo,show reversePair (reversePair a) = a by simp [reversePair]] at e
  exact e

theorem oppositeOrders (h : served C hr b w s a) :
    let u := (w.append both).append insideWord
    let v := (w.append insideWord).append both
    let x := insideEnd (next s)
    let y := next (insideEnd s)
    served C hr b u x (reversePair (common a)) ∧
    served C hr b v y (common (reversePair a)) ∧
    residual C x ≠ residual C y ∧
    (InClass C gTwo (launch b) ⟨gTwo,offer u⟩ ↔
      ¬InClass C gTwo (launch b) ⟨gTwo,offer v⟩) := by
  have l := insidePaid (commonPaid h)
  have r := commonPaid (insidePaid h)
  have ne : ∀ p : Fin 4, -(p+1) ≠ -p+1 := by decide
  refine ⟨l,r,fun e => ne a.1 (congrArg Prod.fst (Frame194.recover l r e)),?_⟩
  rw [(fixedRead l).1,(fixedRead r).1]
  have opp : ∀ t : Fin 4, (eight (-(t+1)) 3 = true ↔ ¬eight (-t+1) 3 = true) := by decide
  exact opp a.1

end Seeker.Orient283
