/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_each_cell_untouched_by_one_double_knock_supplies_the_raw_implication
title: Each cell untouched by one double knock supplies the raw implication
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: Each cell untouched by one double knock supplies the raw implication. Original B06 trial and full union. No autonomous selection is presumed.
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

theorem rightHalf (s : Room) (i : Fin 9) :
    (after 0 s).2.2 ⟨i.val+9,by change _ < 18; omega⟩ = s.2.2 ⟨i.val+9,by change _ < 18; omega⟩ := by
  fin_cases i <;> rfl

theorem leftHalf (s : Room) (i : Fin 9) :
    (after 1 s).2.2 ⟨i.val,by change _ < 18; omega⟩ = s.2.2 ⟨i.val,by change _ < 18; omega⟩ := by
  fin_cases i <;> rfl

theorem byParts {x y z : Memory}
    (u : x.1 = z.1)
    (l : ∀ i : Fin 9, y.2 ⟨i.val,by change _ < 18; omega⟩ =
      z.2 ⟨i.val,by change _ < 18; omega⟩)
    (r : ∀ i : Fin 9, x.2 ⟨i.val+9,by change _ < 18; omega⟩ =
      z.2 ⟨i.val+9,by change _ < 18; omega⟩) : inheritsCell x y z := by
  refine ⟨fun i _ => congrFun u i,fun j e => ?_⟩
  change Fin 18 at j
  by_cases h : j.val < 9
  · exact e.trans (l ⟨j.val,h⟩)
  · let i : Fin 9 := ⟨j.val-9,by omega⟩
    have g : j = (⟨i.val+9,by omega⟩ : Fin 18) := by
      apply Fin.ext
      dsimp [i]
      omega
    rw [g]
    exact r i

theorem listedFirst (s : Room) : (after 0 s).2.1 = s.2.1 := by
  funext i
  fin_cases i <;> rfl

theorem start (s : Room) : inherits (twiceRoom s true) (twiceRoom s false) s := by
  have g := Track294.twoGrid s true
  have u := (listedFirst (after 0 s)).trans (listedFirst s)
  have l := fun i => (leftHalf (after 1 s) i).trans (leftHalf s i)
  have r := fun i => (rightHalf (after 0 s) i).trans (rightHalf s i)
  exact ⟨g.trans (Track294.twoGrid s false).symm,g,
    @byParts (after 0 (after 0 s)).2 (after 1 (after 1 s)).2 s.2 u l r⟩

theorem jointSame (a : Pair) : view (afterTwo a true) = view (afterTwo a false) :=
  (Track294.viewIff _ _).mpr (.inr (Track294.gap a).1)

theorem jointDiff (a : Pair) : view (afterTwo a true) ≠ view a := by
  rw [ne_eq,Track294.viewIff]
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

end Seeker.Fold296
