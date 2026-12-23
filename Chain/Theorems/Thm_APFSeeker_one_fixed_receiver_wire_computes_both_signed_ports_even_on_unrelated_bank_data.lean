/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_one_fixed_receiver_wire_computes_both_signed_ports_even_on_unrelated_bank_data
title: For arbitrary bank contents the same native wire performs entrywise addition and subtraction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: For arbitrary bank contents the same native wire performs entrywise addition and subtraction. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_native_fanout_reads_the_two_held_inputs_and_their_actual_feedback_outputs

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem both (s : Room) (u v : Expr) :
    see s (allOf u v) = (see s u && see s v) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  exact allTrue s.2 u v

theorem invert (s : Room) (e : Expr) : see s (.cross e) = !see s e := rfl

theorem addSub (s : Room) :
    port (runAt meet s) false = limbs s 0 + limbs s 1 ∧
    port (runAt meet s) true = limbs s 0 - limbs s 1 := by
  constructor
  · ext i j
    change asInt (see (runAt (layout combine) s) (tap 0 i j))
      (see (runAt (layout combine) s) (tap 1 i j)) = limbs s 0 i j + limbs s 1 i j
    rw [takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide)]
    simp only [combine,both,invert,limbs]
    cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;> rfl
  · ext i j
    change asInt (see (runAt (layout combine) s) (tap 2 i j))
      (see (runAt (layout combine) s) (tap 3 i j)) = limbs s 0 i j - limbs s 1 i j
    rw [takeSlot _ _ 2 (by decide),takeSlot _ _ 3 (by decide)]
    simp only [combine,both,invert,limbs]
    cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;> rfl

end Seeker.Meet317
