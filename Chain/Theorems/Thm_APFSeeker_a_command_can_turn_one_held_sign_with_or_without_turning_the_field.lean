/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_a_command_can_turn_one_held_sign_with_or_without_turning_the_field
title: One sign advances and its companion returns under both actual settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: One sign advances and its companion returns under both actual settings.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_joint_and_local_knocks_have_the_same_memory_and_the_same_whole_charge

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

theorem pressSign {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) (e : Bool) :
    signAt (pressed j e s) k = spin (signAt s k) ∧
    signAt (pressed j e s) j = signAt s j := by
  have a := beatPaid p e
  have b := turnPaid a j
  have c := turnPaid b j
  unfold pressed
  constructor
  · rw [signOther _ j k ne,signOther _ j k ne,signOther _ j k ne]
    exact pressReading s p.2.2.1.2.2 k e
  · rw [signTurn _ c.2.2.1.2.2,signTurn _ b.2.2.1.2.2,signTurn _ a.2.2.1.2.2,
      pressReading s p.2.2.1.2.2 j e]
    simp [spin]

theorem allPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) (e : Bool) (n : ℕ) :
    paid C hr x (w.append (pulses j e n)) (adjust j e s n) := by
  induction n with
  | zero =>
    rw [pulses,Word.append_nil]
    exact p
  | succ n ih =>
    rw [pulses,← Word.append_assoc]
    exact pressPaid ih j e

theorem settings {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) (e : Bool)
    (h : signAt s k = origin) (a : Signs) :
    signAt (tuned j e a s) k = a ∧ signAt (tuned j e a s) j = signAt s j := by
  have aux (n : ℕ) : signAt (adjust j e s n) k = (spin^[n]) origin ∧
      signAt (adjust j e s n) j = signAt s j := by
    induction n with
    | zero => exact ⟨h,rfl⟩
    | succ n ih =>
      have f := pressSign (allPaid p j e n) k j ne e
      rw [adjust,f.1,f.2,ih.1,ih.2,Function.iterate_succ_apply']
      exact ⟨rfl,rfl⟩
  have count : (spin^[clicks a]) origin = a := by
    rcases a with ⟨u,v⟩
    cases u <;> cases v <;> rfl
  exact ⟨(aux (clicks a)).1.trans count,(aux (clicks a)).2⟩

theorem sameMarks (j : Fin 2) (s : Room) (n : ℕ) :
    (adjust j true s n).2 = (adjust j false s n).2 ∧
    (adjust j true s n).1.1 = (adjust j false s n).1.1 ∧
    (adjust j false s n).1 = s.1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    refine ⟨?_,ih.2⟩
    simp only [adjust,pressed,after,beat,ih.1]

end Seeker.Dual238
