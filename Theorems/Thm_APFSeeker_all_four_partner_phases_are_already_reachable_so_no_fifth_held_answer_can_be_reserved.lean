/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_all_four_partner_phases_are_already_reachable_so_no_fifth_held_answer_can_be_reserved
title: Each of the four possible partner phases already has a paid history from the same start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Each of the four possible partner phases already has a paid history from the same start. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_positive_test_on_the_partner_distinguishes_the_two_returns_while_every_ordinary_move_keeps_the_difference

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

theorem partners (h : served C hr b w s (1,1)) (j : Fin 4) :
    ∃ u : LocalWord, ∃ z : Room, served C hr b (w.append u) z (1,j) ∧ z.1 = s.1 := by
  have a := secondPaid h
  have d := secondPaid a
  have e := secondPaid d
  fin_cases j
  · refine ⟨((nativeWord 1).append (nativeWord 1)).append (nativeWord 1),
      after 1 (after 1 (after 1 s)),?_,rfl⟩
    rw [← Word.append_assoc,← Word.append_assoc]
    exact e
  · exact ⟨.nil _,s,by rw [Word.append_nil]; exact h,rfl⟩
  · exact ⟨nativeWord 1,after 1 s,a,rfl⟩
  · exact ⟨(nativeWord 1).append (nativeWord 1),after 1 (after 1 s),
      by rw [← Word.append_assoc]; exact d,rfl⟩

/-- Give the putative recorder even the freedom to permute the four completed answers.
Every test is run with the very same suffix v and the entire prefix charged. -/
theorem noSpare (h : served C hr b w s (1,1)) (v : LocalWord)
    (f : Fin 4 → Fin 4) (faithful : Function.Injective f)
    (late : ∀ (u : LocalWord) (z : Room) (i : Fin 4),
      served C hr b (w.append u) z (1,i) → z.1 = s.1 →
      ∃ y : Room, served C hr b ((later (w.append u)).append v) y (2,f i) ∧ y.1 = s.1)
    (x : Room) (j : Fin 4)
    (early : served C hr b ((earlier w).append v) x (2,j)) (grid : x.1 = s.1) :
    ∃ (i : Fin 4) (u : LocalWord) (z y : Room),
      served C hr b (w.append u) z (1,i) ∧ z.1 = s.1 ∧
      served C hr b (later (w.append u)) (after 0 z) (2,i) ∧
      served C hr b ((later (w.append u)).append v) y (2,j) ∧
      joined C hr b ((earlier w).append v) ((later (w.append u)).append v) x y := by
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective faithful j
  obtain ⟨u,z,e,g⟩ := partners h i
  obtain ⟨y,a,bg⟩ := late u z i e g
  rw [hi] at a
  exact ⟨i,u,z,y,e,g,asHeld (lateRun e),a,Own281.samePhase early a (grid.trans bg.symm)⟩

end Seeker.Raw286
