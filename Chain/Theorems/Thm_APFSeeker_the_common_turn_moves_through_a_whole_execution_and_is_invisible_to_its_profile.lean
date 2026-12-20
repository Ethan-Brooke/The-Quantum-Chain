/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_common_turn_moves_through_a_whole_execution_and_is_invisible_to_its_profile
title: Each quarter turn transports every executed endpoint and preserves its B01 class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Each quarter turn transports every executed endpoint and preserves its B01 class. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_common_quarter_turn_commutes_with_every_executed_native_step

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem one {g : Ctx} (x : St g) : spin 1 x = state (0,1) x :=
  Prod.ext (Prod.ext rfl (encode _)) rfl

theorem add {g : Ctx} (m n : ℕ) (x : St g) :
    spin (m+n) x = spin m (spin n x) :=
  Prod.ext (Function.iterate_add_apply shift m n x.1) rfl

theorem period {g : Ctx} (x : St g) : spin 4 x = x :=
  Prod.ext (Prod.ext rfl (fieldCycle _)) rfl

theorem move {g h : Ctx} (n : ℕ) (w : Word Fr g h) {x : St g} {y : St h}
    (p : Executes step w x y) : Executes step w (spin n x) (spin n y) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [Nat.add_comm,add 1 n x,add 1 n y,one,one]
    exact rotated w ih

theorem sameClass (C : NNReal) (n : ℕ) (x : Room) : cls C (spin n x) = cls C x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm,add 1 n x,one]
    exact (CornerScalar.physical C (0,1) (by decide) _).trans ih

theorem back {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (r : Executes step w (spin 1 x) y) : Executes step w x (spin 3 y) := by
  have a := move 3 w r
  rw [← add,show (3:ℕ)+1 = 4 from rfl,period] at a
  exact a

theorem cancel {g : Ctx} (x : St g) : spin 1 (spin 3 x) = x :=
  (add 1 3 x).symm.trans (period x)

end Seeker.Cross261
