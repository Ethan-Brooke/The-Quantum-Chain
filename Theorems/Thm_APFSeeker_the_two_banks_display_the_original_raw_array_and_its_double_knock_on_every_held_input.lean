/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_two_banks_display_the_original_raw_array_and_its_double_knock_on_every_held_input
title: Each selected bank agrees with the two native turns before any choice of pairing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: Each selected bank agrees with the two native turns before any choice of pairing. The original world is supplied.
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

theorem pairBits (s : Room) (k : Bool) :
    corners s k =
      pairM (valNum (signAt (if k then after 0 s else s) 0))
        (valNum (signAt (if k then after 1 s else s) 1)) := by
  rw [← (tapValues s k).1,← (tapValues s k).2]
  have rule (x y : Bool) : (if decide (x = y) then (1:ℤ) else -1) = signZ x * signZ y := by
    cases x <;> cases y <;> rfl
  ext i j
  unfold corners arm
  rw [eqSignBit,rule]
  fin_cases i <;> fin_cases j <;> rfl

theorem raw (s : Room) : joint s.2 = pairM (valNum (signAt s 0)) (valNum (signAt s 1)) := by
  rw [joint,parts,parts]
  rfl

theorem armExact (s : Room) (h : ∀ j, held (context89 s.2 j)) (k : Bool) :
    corners s k = rot k (joint s.2) := by
  rw [pairBits,raw]
  cases k
  · rfl
  · simp only [if_true,rot, signTurn s h]
    generalize signAt s 0 = u
    generalize signAt s 1 = v
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem together (a b : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    limbs (banks a b s) 0 = rot a (joint s.2) ∧
    limbs (banks a b s) 1 = rot b (joint s.2) := by
  rw [(forked a b s).1,(forked a b s).2,armExact s h,armExact s h]
  exact ⟨rfl,rfl⟩

end Seeker.Meet317
