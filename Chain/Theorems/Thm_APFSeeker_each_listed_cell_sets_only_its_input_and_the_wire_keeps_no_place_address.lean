/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_each_listed_cell_sets_only_its_input_and_the_wire_keeps_no_place_address
title: The side wire changes only the two feedback inputs and preserves each listed side on every raw memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The side wire changes only the two feedback inputs and preserves each listed side on every raw memory. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoLocalSideSettingsAndTheFourOrdinaryUpdatesOfEachRing

set_option autoImplicit false

namespace Seeker.Setting282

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem gate (a : Bool) (x y : Form) :
    (value x || !value (if a then .beside x y else .cross (.beside x (.cross y)))) =
      (value x || !value y) := by
  cases a
  · exact Raw280.logic _ _
  · change (value x || !(value x || value y)) = _
    cases value x <;> cases value y <;> rfl

theorem untouched (a : Setting) (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims (mask a) m) = Raw280.side i m := by
  fin_cases i
  · change (value (m.1 0) || !value (drawCell twoModulators.dims m (setExpr (a 0) 0 2))) = _
    cases a 0
    · exact gate false (m.1 0) (m.2 0)
    · exact gate true (m.1 0) (m.2 0)
  · change (value (m.1 1) || !value (drawCell twoModulators.dims m (setExpr (a 1) 1 11))) = _
    cases a 1
    · exact gate false (m.1 1) (m.2 9)
    · exact gate true (m.1 1) (m.2 9)

theorem free (a : Setting) : charge (setWord a) = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (mask a)) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,hi,m,h⟩ := Finset.mem_filter.mp e
    exact h (untouched a m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (mask a))) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators (mask a))).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]

theorem setRuns (a : Setting) (s : Room) : Executes step (setWord a) s (setRoom a s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem listed (a : Setting) (s : Room) : (setRoom a s).2.1 = s.2.1 := by
  funext i
  fin_cases i <;> rfl

theorem setReading (a : Setting) (s : Room) (lit : ∀ i, value (s.2.1 i) = true) (k : Fin 2) :
    context89 (setRoom a s).2 k = (a k,(context89 s.2 k).2) := by
  rcases (show k = 0 ∨ k = 1 by revert k; decide) with rfl|rfl
  · apply Prod.ext
    · change value (drawCell twoModulators.dims s.2 (setExpr (a 0) 0 2)) = a 0
      cases a 0
      · exact Raw280.low _ _ (lit 0)
      · change (value (s.2.1 0) || value (s.2.2 0)) = true
        rw [lit]
        rfl
    · funext j
      fin_cases j <;> rfl
  · apply Prod.ext
    · change value (drawCell twoModulators.dims s.2 (setExpr (a 1) 1 11)) = a 1
      cases a 1
      · exact Raw280.low _ _ (lit 1)
      · change (value (s.2.1 1) || value (s.2.2 9)) = true
        rw [lit]
        rfl
    · funext j
      fin_cases j <;> rfl

end Seeker.Setting282
