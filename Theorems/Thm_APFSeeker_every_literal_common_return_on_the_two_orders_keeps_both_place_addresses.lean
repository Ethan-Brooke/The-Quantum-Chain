/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_every_literal_common_return_on_the_two_orders_keeps_both_place_addresses
title: Both place addresses are necessary and sufficient to merge the two mark memories literally
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Both place addresses are necessary and sufficient to merge the two mark memories literally. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_syntax_of_a_wire_carries_each_missing_place_test_through_any_common_native_word
import Theorems.Thm_APFSeeker_one_wire_returns_both_rings_to_the_prepared_reading_and_keeps_no_address_on_any_input

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

theorem feedback (D : Distinction C hr b u v x y) :
    x.2.2 0 ≠ y.2.2 0 ∧ x.2.2 9 ≠ y.2.2 9 := by
  have x0 : value (x.2.2 0) = false := congrArg Prod.fst D.1.2.2.1
  have x9 : value (x.2.2 9) = true := congrArg Prod.fst D.1.2.2.2
  have y0 : value (y.2.2 0) = true := congrArg Prod.fst D.2.1.2.2.1
  have y9 : value (y.2.2 9) = false := congrArg Prod.fst D.2.1.2.2.2
  exact ⟨fun e => Bool.false_ne_true (x0.symm.trans ((congrArg value e).trans y0)),
    fun e => Bool.false_ne_true (y9.symm.trans ((congrArg value e.symm).trans x9))⟩

theorem initial (D : Distinction C hr b u v x y) (i : Fin 2) :
    Flag i gTwo.2 x.2 y.2 := by
  refine ⟨rfl,control false,control true,⟨fun _ _ => rfl,?_⟩,?_⟩
  · change ∀ j : Fin 18, x.2.2 j = y.2.2 j → (control false).2 j = (control true).2 j
    intro j e
    fin_cases j <;> first | rfl | exact False.elim ((feedback D).1 e) | exact False.elim ((feedback D).2 e)
  · fin_cases i <;> decide +kernel

/-- Applies to the native word on both arms, with any terminal context. -/
theorem lower (D : Distinction C hr b u v x y)
    {g : Ctx} (p : Word Fr gTwo g) {l r : St g}
    (a : Executes step p x l) (c : Executes step p y r) (eq : l.2 = r.2) :
    charge resetWord ⊆ charge p := by
  classical
  rw [charged]
  intro k e
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp e
  by_contra miss
  exact different (many i p miss (initial D i) a c) eq

theorem price (D : Distinction C hr b u v x y)
    {g : Ctx} (p : Word Fr gTwo g) {l r : St g}
    (a : Executes step p x l) (c : Executes step p y r) (eq : l.2 = r.2) :
    2 ≤ (charge p).card := by
  have size : (charge resetWord).card = 2 := by
    rw [charged,Finset.card_map,Finset.card_univ]
    exact Fintype.card_fin 2
  exact size ▸ Finset.card_le_card (lower D p a c eq)

theorem rawDifference (D : Distinction C hr b u v x y) :
    (folded x).2 ≠ (folded y).2 := by
  intro eq
  have e := price D foldWord (folding x) (folding y) eq
  rw [free,Finset.card_empty] at e
  exact Nat.not_succ_le_zero 1 e

end Seeker.Raw280
