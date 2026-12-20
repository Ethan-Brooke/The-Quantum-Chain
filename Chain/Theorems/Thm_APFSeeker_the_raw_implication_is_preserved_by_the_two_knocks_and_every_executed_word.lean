/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_raw_implication_is_preserved_by_the_two_knocks_and_every_executed_word
title: The raw implication is preserved by the two knocks and every executed word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The raw implication is preserved by the two knocks and every executed word. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_agreement_of_two_raw_expressions_propagates_cell_by_cell_along_every_wire

set_option autoImplicit false

namespace Seeker.Fold296

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

open APFMark.Inside (knockFirst knockSecond firstRingWire secondRingWire
  firstCellIn secondCellIn feedBack)

theorem both {x y z : Memory} (h : inheritsCell x y z) :
    inheritsCell (knockFirst (knockSecond x)) (knockFirst (knockSecond y))
      (knockFirst (knockSecond z)) := by
  have r : inheritsCell (knockSecond x) (knockSecond y) (knockSecond z) :=
    inheritRepeat (inheritWire h (feedBack twoModulators 1 9)) (secondRingWire secondCellIn) 4
  exact inheritRepeat (inheritWire r (feedBack twoModulators 0 0)) (firstRingWire firstCellIn) 4

theorem fragment {g k : Ctx} (f : Fr g k) {x y z : St g} (h : inherits x y z) :
    inherits (act f x) (act f y) (act f z) := by
  obtain ⟨e,d,r⟩ := h
  cases f with
  | grid b f =>
    exact ⟨congrArg (APFPaper6.TiedGrid.act f) e,congrArg (APFPaper6.TiedGrid.act f) d,r⟩
  | marks g f =>
    cases f with
    | wire v => exact ⟨e,d,inheritWire r v⟩
    | read i => exact ⟨e,d,r⟩
  | knockBoth g =>
    refine ⟨?_,?_,both r⟩
    · simp only [act,e]
    · simp only [act,d]

theorem along {g k : Ctx} (w : Word Fr g k)
    {x y z : St g} {p q r : St k} (h : inherits x y z)
    (l : Executes step w x p) (m : Executes step w y q) (n : Executes step w z r) :
    inherits p q r := by
  induction w with
  | nil =>
    subst p
    subst q
    subst r
    exact h
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := l
    obtain ⟨_,⟨_,rfl⟩,b⟩ := m
    obtain ⟨_,⟨_,rfl⟩,c⟩ := n
    exact ih (fragment f h) a b c

end Seeker.Fold296
