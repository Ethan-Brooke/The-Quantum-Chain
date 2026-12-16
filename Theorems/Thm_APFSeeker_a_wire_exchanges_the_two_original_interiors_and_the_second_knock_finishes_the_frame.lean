/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_a_wire_exchanges_the_two_original_interiors_and_the_second_knock_finishes_the_frame
title: The original interior wire and the knock of the second place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Proved for the stated private research scope.
statement: Both moves are executed on the same room, with the full task after each and the complete union of keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_held_readings_carry_the_frame_and_exchange_the_two_relays

set_option autoImplicit false

namespace Seeker.Frame194

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (frame relayBack)
open APFSib.Links (iTurn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Revive192 (previous back)
open Seeker.Reflection193 (flipRoom flipWord)
open Seeker.Cells151 (residual)

theorem exchangeRuns (s : Room) : Executes step exchangeWord s (exchangeRoom s) := by
  refine ⟨exchangeRoom s, ⟨trivial, Prod.ext rfl (Prod.ext ?_ ?_)⟩, rfl⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem exchangeCost : charge exchangeWord ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators exchangeWire)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost exchangeWire

theorem swapCtx (s : Room) :
    context89 (exchangeRoom s).2 0 = context89 s.2 1 ∧
    context89 (exchangeRoom s).2 1 = context89 s.2 0 := by
  constructor <;> apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem keepOther (s : Room) (u k : Fin 2) (ne : u ≠ k) :
    context89 (after k s).2 u = context89 s.2 u := by
  change context89 (Knock132.afterMem k s.2) u = _
  rw [Knock132.contextAction]
  exact Function.update_of_ne ne _ _

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem swapPaid (h : served C hr b w s a) :
    served C hr b (w.append exchangeWord) (exchangeRoom s) (a.2,a.1) := by
  have task := Series150.keepsTask C hr s (exchangeRoom s) rfl h.2.1 h.1.2.2.1
  exact ⟨addRun C hr b _ _ _ _ h.1 (exchangeRuns s) exchangeCost task,h.2.1,
    (swapCtx s).1.trans h.2.2.2,(swapCtx s).2.trans h.2.2.1⟩

theorem secondPaid (h : served C hr b w s a) :
    served C hr b (w.append (nativeWord 1)) (after 1 s) (a.1,a.2+1) := by
  refine ⟨addRun C hr b _ _ _ _ h.1 (Knock132.nativeRuns 1 s) (Knock132.nativeCost 1)
    (Knock132.keepTask C hr 1 s h.2.1 h.1.2.2.1),?_,
    (keepOther s 0 1 (by decide)).trans h.2.2.1,Prepare150.advance 1 s a.2 h.2.2.2⟩
  rw [Prepare150.ownAfter]
  exact h.2.1

theorem firstPaid (h : served C hr b w s a) :
    served C hr b (w.append (nativeWord 0)) (after 0 s) (a.1+1,a.2) := by
  refine ⟨addRun C hr b _ _ _ _ h.1 (Knock132.nativeRuns 0 s) (Knock132.nativeCost 0)
    (Knock132.keepTask C hr 0 s h.2.1 h.1.2.2.1),?_,
    Prepare150.advance 0 s a.1 h.2.2.1,(keepOther s 1 0 (by decide)).trans h.2.2.2⟩
  rw [Prepare150.ownAfter]
  exact h.2.1

theorem mirrorPaid (h : served C hr b w s a) :
    served C hr b (w.append mirrorWord) (mirror s) (spin a) := by
  have d := secondPaid (swapPaid h)
  rw [Word.append_assoc] at d
  exact d

end Seeker.Frame194
