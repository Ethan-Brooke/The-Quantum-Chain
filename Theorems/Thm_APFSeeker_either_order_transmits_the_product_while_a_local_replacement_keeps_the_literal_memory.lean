/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_either_order_transmits_the_product_while_a_local_replacement_keeps_the_literal_memory
title: The product and the bypass have the same book and the same complete marks at the end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: The product and the bypass have the same book and the same complete marks at the end.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_a_command_chosen_by_one_sign_alone_sends_the_calibrated_reading

set_option autoImplicit false

namespace Seeker.Dual238

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)

theorem secondLeg {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j)
    (a b : Signs) (e : Bool) :
    let y := landed k j a b e s
    paid C hr x (w.append (trip k j a b e)) y ∧
    signAt y k = a ∧ signAt y j = b ∧
    offeredNumber y k = localNumber a ∧ offeredNumber y j = localNumber b ∧
    amplitude y = 2 * localNumber a * localNumber (if e then b else origin) := by
  intro y
  obtain ⟨q,f,g,d⟩ := firstLeg p h k j ne a
  have t := settings q j k (Ne.symm ne) e g b
  have u : signAt y k = a := t.2.trans f
  have v : signAt y j = b := t.1
  refine ⟨?_,u,v,(readsOwn y k).trans (congrArg localNumber u),
    (readsOwn y j).trans (congrArg localNumber v),?_⟩
  · rw [trip,← Word.append_assoc,← Word.append_assoc]
    exact allPaid q k e (clicks b)
  · dsimp only [y,landed]
    cases e
    · have z := (sameMarks k (harbor j a s) (clicks b)).2.2
      have eq : amplitude (tuned k false b (harbor j a s)) = amplitude (harbor j a s) :=
        congrArg (fun grid => amplitude (grid,s.2)) z
      rw [eq,d]
      exact mul_right_comm _ _ _
    · apply mul_right_cancel₀ (show localNumber origin ≠ 0 by decide)
      rw [tuneReading amplitude turnAfter,d]
      simp only [↓reduceIte]
      ring

theorem sameReceiver (k j : Fin 2) (a b : Signs) (s : Room) :
    (landed k j a b true s).2 = (landed k j a b false s).2 ∧
    (landed k j a b true s).1.1 = (landed k j a b false s).1.1 ∧
    (landed k j a b false s).1 = (harbor j a s).1 :=
  sameMarks k (harbor j a s) (clicks b)

theorem bothWays {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (a b : Signs) :
    amplitude (landed 0 1 a b true s) = 2 * localNumber a * localNumber b ∧
    amplitude (landed 1 0 b a true s) = 2 * localNumber a * localNumber b := by
  have l := (secondLeg p h 0 1 (by decide) a b true).2.2.2.2.2
  have r := (secondLeg p h 1 0 (by decide) b a true).2.2.2.2.2
  exact ⟨l,r.trans (mul_right_comm _ _ _)⟩

theorem choiceMatters {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j) (a b : Signs) :
    amplitude (landed k j a b true s) = amplitude (landed k j a b false s) ↔
      b = origin := by
  rw [(secondLeg p h k j ne a b true).2.2.2.2.2,
    (secondLeg p h k j ne a b false).2.2.2.2.2]
  rcases a with ⟨u,v⟩
  rcases b with ⟨r,t⟩
  cases u <;> cases v <;> cases r <;> cases t <;> decide

end Seeker.Dual238
