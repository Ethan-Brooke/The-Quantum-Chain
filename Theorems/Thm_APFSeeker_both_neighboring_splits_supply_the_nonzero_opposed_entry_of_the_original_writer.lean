/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_both_neighboring_splits_supply_the_nonzero_opposed_entry_of_the_original_writer
title: Both split members contribute to the opposed entry through the actual sixth tick and writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: Both split members contribute to the opposed entry through the actual sixth tick and writer. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoFifthTickFlanksAndTheirSharesOfTheOriginalHomeWrite

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

open APFPaper6.TwoWays (jadd)
open APFPaper6.TwoWaysGrid (gainPair)
open APFSib.Undoing (famSum_pair)

theorem atWest (b : Bool) :
    gather (four b).1.2 2 west ((five b).1.2 site west) := by
  apply localTick
  · cases b <;> unfold rawRows Raw <;> decide +kernel
  · cases b <;> unfold rawRows Raw <;> decide +kernel

theorem bothFlanks (b : Bool) (p : V3) (h : p = west ∨ p = light) :
    (five b).1.2 site p = jadd (flank b p splitA) (flank b p splitB) := by
  have d : gather (four b).1.2 2 p ((five b).1.2 site p) := by
    rcases h with rfl|rfl
    · exact atWest b
    · exact atLight b
  obtain ⟨_,_,_,_,x,y⟩ := d
  rw [famSum_pair] at x y
  exact Prod.ext x y

theorem linear (a b c d : Joint2) :
    towardHome (jadd a b) (jadd c d) = jadd (towardHome a c) (towardHome b d) := by
  apply Prod.ext <;> ext <;>
    simp only [towardHome,gainPair,jadd,nadd,trueFrom,MarkWorld.relay] <;> ring

theorem arrives (b : Bool) :
    gainPair false ((six b).1.2 site site) = jadd (share b splitA) (share b splitB) := by
  change towardHome ((five b).1.2 site west) ((five b).1.2 site light) = _
  rw [bothFlanks b west (Or.inl rfl),bothFlanks b light (Or.inr rfl)]
  exact linear _ _ _ _

theorem pieces :
    share false splitA = piece 2 ∧ share false splitB = piece (-2) ∧
    share true splitA = piece (-2) ∧ share true splitB = piece 2 := by
  decide +kernel

theorem written (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    (flatWrite named83).1.2 site site = jadd (share b splitA) (share b splitB) := by
  have e := (original C hc hr b).2.2.1.2
  rw [e]
  change TwoWaysGrid.onlyAtJ site site (gainPair false ((six b).1.2 site site)) site site = _
  simpa only [TwoWaysGrid.onlyAtJ,and_self,if_true] using arrives b

end Seeker.Neighbors199
