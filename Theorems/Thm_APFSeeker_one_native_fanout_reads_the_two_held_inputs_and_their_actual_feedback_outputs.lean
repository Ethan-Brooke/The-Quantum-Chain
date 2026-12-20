/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_one_native_fanout_reads_the_two_held_inputs_and_their_actual_feedback_outputs
title: One simultaneous wire reads the unchanged signs and both original knock outputs before any projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: One simultaneous wire reads the unchanged signs and both original knock outputs before any projection. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoRawSignBanksAndTheirTwoSignedSumsAtOneReceiver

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

theorem takeSlot (f : ℕ → Four) (s : Room) (n : ℕ) (h : n < 4) (i j : Fin 2) :
    see (runAt (layout f) s) (tap n i j) = see s (f n i j) := by
  interval_cases n <;> fin_cases i <;> fin_cases j <;> rfl

theorem tapValues (s : Room) (k : Bool) :
    (see s (leftTap k 0),see s (leftTap k 1)) =
      signAt (if k then after 0 s else s) 0 ∧
    (see s (rightTap k 0),see s (rightTap k 1)) =
      signAt (if k then after 1 s else s) 1 := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem eqSignBit (s : Room) (u v : Expr) :
    see s (eqSign u v) = decide (see s u = see s v) := by
  change (!(see s u || see s v) || !(!see s u || !see s v)) = _
  cases see s u <;> cases see s v <;> rfl

theorem forked (a b : Bool) (s : Room) :
    limbs (banks a b s) 0 = corners s a ∧ limbs (banks a b s) 1 = corners s b := by
  constructor
  · ext i j
    unfold limbs banks fork
    rw [takeSlot _ _ _ (by decide)]
    rfl
  · ext i j
    unfold limbs banks fork
    rw [takeSlot _ _ _ (by decide)]
    rfl

end Seeker.Meet317
