/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_nonzero_original_write_forgets_the_full_input_members_but_keeps_the_unordered_shares
title: The whole receiver loses the full incoming members and keeps the same two projected shares in exchanged order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: The whole receiver loses the full incoming members and keeps the same two projected shares in exchanged order. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_neighboring_splits_supply_the_nonzero_opposed_entry_of_the_original_writer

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

theorem sourceSign (b : Bool) (p : V3) (hp : p = west ∨ p = light)
    (j : Joint2) (h : provided b p j) : equalRows j ↔ b = true := by
  cases b <;> rcases hp with rfl|rfl <;> rcases h with rfl|rfl <;>
    unfold equalRows <;> decide +kernel

theorem noSource (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (p : V3) (hp : p = west ∨ p = light) :
    let afterWrite := fun b => act (writer site) (six b)
    ¬ ∃ d : Room → Joint2, ∀ b, ∃ j, provided b p j ∧ ∃ f : Num4 → Num4,
        Function.Injective f ∧ d (afterWrite b) = (f j.1,f j.2) := by
  intro afterWrite
  rintro ⟨d,h⟩
  have fixed (b : Bool) : equalRows (d (afterWrite b)) ↔ b = true := by
    obtain ⟨j,m,f,hf,e⟩ := h b
    rw [e]
    exact hf.eq_iff.trans (sourceSign b p hp j m)
  have same : afterWrite false = afterWrite true := (erased C hc hr).2.1
  exact Bool.false_ne_true ((fixed false).mp (same.symm ▸ (fixed true).mpr rfl))

theorem samePieces (b : Bool) (j : Joint2) :
    counted b j ↔ j = piece 2 ∨ j = piece (-2) := by
  obtain ⟨a,c,d,e⟩ := pieces
  cases b
  · rw [counted,a,c]
  · rw [counted,d,e,or_comm]

theorem positive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    Executes step throughFive (launch b) (five b) ∧
    (∀ p, p = west ∨ p = light → gather (four b).1.2 2 p ((five b).1.2 site p)) ∧
    step late gTwo (TickOrbit101.tick .third) (five b) (six b) ∧
    step gTwo gTwo (writer site) (six b) (flatWrite named83) ∧
    (flatWrite named83).1.2 site site = jadd (share b splitA) (share b splitB) ∧
    (flatWrite named83).1.2 site site = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) ∧
    (∀ j, counted b j → j ≠ zeroJ ∧ j ≠ (flatWrite named83).1.2 site site) ∧
    Complete C hr b Coupling.trial (flatFinish named83) := by
  obtain ⟨r,_,wr,t⟩ := original C hc hr b
  obtain ⟨_,_,_,go,act6,_⟩ := wordCuts b
  have a := written C hc hr b
  have exactValue : (flatWrite named83).1.2 site site = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by
    rw [a]
    cases b <;> decide +kernel
  refine ⟨r,go,?_,act6,wr,a,exactValue,?_,t⟩
  · rintro _ (rfl|rfl)
    · exact atWest b
    · exact atLight b
  · intro j h
    rw [exactValue]
    rcases (samePieces b j).mp h with rfl|rfl <;> decide +kernel

end Seeker.Neighbors199
