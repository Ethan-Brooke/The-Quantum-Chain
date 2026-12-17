/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_a_command_chosen_by_one_sign_alone_sends_the_calibrated_reading
title: A single sign sets the calibrated arriving amplitude before the second operation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: A single sign sets the calibrated arriving amplitude before the second operation.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_a_command_can_turn_one_held_sign_with_or_without_turning_the_field
import Theorems.Thm_APFSeeker_the_three_ticks_carry_the_served_amplitude_outward_on_the_same_paid_trial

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

theorem originalGain (m : Memory) :
    depart (afterService89 m) = (⟨0,4⟩ : GaussianInt) := by
  have g : (afterService89 m).1 = (flatWrite m).1 :=
    (Seeker.Return.pairRun Seeker.Return.order (flatFinish m)).2.2.1
  have c : depart (afterService89 m) = depart (flatWrite m) := by
    simp only [depart,amplitude,sent,g]
  rw [c]
  change (let F := CornerScalar.field (0,-4) (APFPaper6.TwoWaysGrid.tiedAt site)
          let q := (tickSecond 0 (tickSecond 2 (tickSecond 1 F)) site ⟨1,1,1⟩).2
          (⟨q.r,q.x⟩ : GaussianInt)) = _
  decide

theorem prepare {C : NNReal} {hr : Respects C} {x r : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w r) (dep : depart r = (⟨0,4⟩ : GaussianInt)) :
    ∃ (u : Word Fr gTwo gTwo) (s : Room), paid C hr x (w.append u) s ∧
      s.1 = r.1 ∧ initial s := by
  obtain ⟨u,s,h,g,a,b⟩ := pairAfter p origin origin
  refine ⟨u,s,h,g,a,b,?_⟩
  unfold depart amplitude sent at dep ⊢
  rw [g]
  exact dep

theorem tuneReading (read : Room → GaussianInt)
    (h : ∀ (s : Room) (j : Fin 2), read (pressed j true s) = quarter * read s)
    (s : Room) (j : Fin 2) (a : Signs) :
    read (tuned j true a s) * localNumber origin = read s * localNumber a := by
  have aux (n : ℕ) : read (adjust j true s n) = read s * quarter ^ n := by
    induction n with
    | zero => simp [adjust]
    | succ n ih =>
      rw [adjust,h,ih,pow_succ]
      ring
  have value : quarter ^ clicks a * localNumber origin = localNumber a := by
    rcases a with ⟨u,v⟩
    cases u <;> cases v <;> decide
  rw [tuned,aux,mul_assoc,value]

theorem firstLeg {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j) (a : Signs) :
    paid C hr x ((w.append (dial j true a)).append sail) (harbor j a s) ∧
    signAt (harbor j a s) k = a ∧ signAt (harbor j a s) j = origin ∧
    amplitude (harbor j a s) = 2 * localNumber origin * localNumber a := by
  have z (i : Fin 2) : signAt s i = origin := by
    fin_cases i
    · exact h.1
    · exact h.2.1
  have v := settings p k j ne true (z k) a
  refine ⟨sailPaid (allPaid p j true (clicks a)),v.1,v.2.trans (z j),?_⟩
  have base : depart s = 2 * localNumber origin * localNumber origin :=
    h.2.2.trans (by decide)
  apply mul_right_cancel₀ (show localNumber origin ≠ 0 by decide)
  change depart (tuned j true a s) * _ = _
  rw [tuneReading depart turnBefore,base]
  ring

end Seeker.Dual238
