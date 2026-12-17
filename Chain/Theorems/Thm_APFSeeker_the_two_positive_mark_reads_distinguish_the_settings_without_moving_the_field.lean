/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_two_positive_mark_reads_distinguish_the_settings_without_moving_the_field
title: Each chosen mark test executes precisely on its positive setting and removing its read restores either setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: Each chosen mark test executes precisely on its positive setting and removing its read restores either setting. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_omitting_the_pure_mark_tests_preserves_every_successful_endpoint_and_the_exact_ledger
import Definitions.Def_APFSeeker_TheTwoPositiveRingOffersBeforeTheCommonRereadOrRemake

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem observed (a : Pair) (s : Room) (g : Bool) :
    value ((prepared a s).2.2 (if g then 3 else 4)) = permitted a g := by
  have x : APFMark.Inside.readsCell (APFMark.Inside.firstOf (prepared a s).2) =
      (Interface149.input a.1,eight a.1) := (setPair a s).1.1
  cases g
  · exact congrFun (congrArg Prod.snd x) 3
  · exact congrFun (congrArg Prod.snd x) 2

theorem offered (a : Pair) (s : Room) (g : Bool) (z : Room) :
    Executes step (ask g) (prepared a s) z ↔
      permitted a g = true ∧ z = prepared a s := by
  exact (Tap150.runIff (if g then 3 else 4) (prepared a s) z).trans
    (and_congr (iff_of_eq (congrArg (fun q => q = true) (observed a s g))) Iff.rfl)

theorem selected (b g : Bool) (s z : Room) :
    Executes step (ask g) (prepared (phasePair b) s) z ↔
      b = g ∧ z = prepared (phasePair b) s := by
  rw [offered]
  have k : permitted (phasePair b) g = true ↔ b = g := by
    cases b <;> cases g <;> decide +kernel
  rw [k]

theorem askCost (g : Bool) : charge (ask g) ⊆ keys := Tap150.cost _

theorem noTest (g : Bool) (s : Room) : Executes step (loose (ask g)) s s := by
  let j : Fin 18 := if g then 3 else 4
  have k := (Tap150.swapAction j (Tap150.swapped j s)).trans (Tap150.undo j s)
  exact ⟨Tap150.swapped j s,⟨trivial,(Tap150.swapAction j s).symm⟩,s,⟨trivial,k.symm⟩,rfl⟩

theorem scope (s : Room) :
    Executes step (ask false) (prepared (1,2) s) (prepared (1,2) s) ∧
    ¬ (∃ y, Executes step (ask false) (prepared (2,2) s) y) ∧
    Executes step (loose (ask false)) (prepared (2,2) s) (prepared (2,2) s) ∧
    charge (loose (ask false)) = charge (ask false) := by
  refine ⟨(selected false false s _).mpr ⟨rfl,rfl⟩,?_,noTest _ _,sameCharge _⟩
  rintro ⟨y,h⟩
  exact (by decide : true ≠ false) ((selected true false s y).mp h).1

end Seeker.Route208
