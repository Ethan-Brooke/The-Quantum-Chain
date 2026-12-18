/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_relative_sign_turn_has_no_standalone_key_and_preserves_the_listed_readings
title: The conditional relative turn preserves the listed readings even outside the drawn sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The conditional relative turn preserves the listed readings even outside the drawn sector. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RelativeSignTurnsAndGateUpdatesWithoutChangingTheOrderOfTheTwoOutputs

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

theorem xorSide (x y : Bool) :
    (x || !(!((!(x || y)) || !(!x || !y)))) = (x || !y) := by
  cases x <;> cases y <;> rfl

theorem untouched (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims signWire m) = Raw280.side i m := by
  fin_cases i
  · exact xorSide (value (m.1 0)) (value (m.2 0))
  · rfl

theorem free : charge (atom true) = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators signWire) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,hi,m,h⟩ := Finset.mem_filter.mp e
    exact h (untouched m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators signWire)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators signWire)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]

theorem turn (s : Room) (lit : value (s.2.1 0) = true) :
    context89 (advance true s).2 0 = command true (context89 s.2 0) := by
  apply Prod.ext
  · change (!((!(value (s.2.1 0) || value (s.2.2 0))) ||
      !(!value (s.2.1 0) || !value (s.2.2 0)))) = !value (s.2.2 0)
    rw [lit]
    cases value (s.2.2 0) <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem one (c : Bool) (s : Room) (lit : value (s.2.1 0) = true) :
    Executes step (atom c) s (advance c s) ∧ charge (atom c) = ∅ ∧
    (advance c s).1 = s.1 ∧ (advance c s).2.1 = s.2.1 ∧
    context89 (advance c s).2 1 = context89 s.2 1 ∧
    context89 (advance c s).2 0 = command c (context89 s.2 0) := by
  cases c
  · refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_,rfl,?_,Profile186.other s 0 1 (by decide),
      Split150.tickReading 0 s⟩
    · change keptFrag _ _ _ (tick 0) ∪ ∅ = ∅
      rw [Split150.keptTick,Finset.empty_union]
    · funext i
      fin_cases i <;> rfl
  · refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,free,rfl,?_,?_,turn s lit⟩
    · funext i
      fin_cases i <;> rfl
    · apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;> rfl

end Seeker.Orient283
