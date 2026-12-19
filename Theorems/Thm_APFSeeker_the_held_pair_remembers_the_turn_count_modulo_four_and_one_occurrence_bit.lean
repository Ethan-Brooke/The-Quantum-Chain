/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_the_held_pair_remembers_the_turn_count_modulo_four_and_one_occurrence_bit
title: Every finite history on the enabled receiver has one phase residue and one occurrence bit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: Every finite history on the enabled receiver has one phase residue and one occurrence bit. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ARecordOfMotionAndTheActualReturnOfTheSecondRing

set_option autoImplicit false

namespace Seeker.Raw289

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem phaseUpdate (c : Bool) (p q : Fin 4) :
    nextPair true p q c =
      (p + (if c then 1 else 0),target (input q || c) q) := by
  revert c p q
  decide +kernel

theorem fuse (q : Fin 4) (c d : Bool) :
    target (input (target (input q || c) q) || d) (target (input q || c) q) =
    target (input q || (c || d)) q := by
  revert q c d
  decide +kernel

theorem sumMod (n : ℕ) (c : Bool) :
    (if c then 1 else 0) + (⟨n % 4,Nat.mod_lt n (by decide)⟩ : Fin 4) =
    ⟨(n + if c then 1 else 0) % 4,Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  cases c <;> simp [Fin.val_add,Nat.add_comm 1,Nat.add_mod]

theorem accumulated (p q : Fin 4) (t : List Bool) :
    positions true t (p,q) =
      (p + (⟨knocks t % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4),target (input q || occurs t) q) := by
  induction t generalizing p q with
  | nil =>
    have e : ∀ i, target (input i || false) i = i := by decide
    change (p,q) = (p + 0,target (input q || false) q)
    rw [add_zero,e]
  | cons c t ih =>
    rw [positions,phaseUpdate,ih,fuse,occurs,knocks,add_assoc,sumMod]

theorem clearedPair (p q : Fin 4) (t : List Bool) :
    positions true t (p,target false q) =
      (p + (⟨knocks t % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4),target (occurs t) (target false q)) := by
  rw [accumulated,(partnerFinish false q).2.1,Bool.false_or]

theorem exactPair (p q : Fin 4) (t u : List Bool) :
    positions true t (p,target false q) = positions true u (p,target false q) ↔
    knocks t % 4 = knocks u % 4 ∧ occurs t = occurs u := by
  rw [clearedPair,clearedPair,Prod.mk.injEq,add_right_inj,Fin.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,(partnerFinish (occurs t) _).2.1.symm.trans
      ((congrArg input b).trans (partnerFinish (occurs u) _).2.1)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,by rw [b]⟩

end Seeker.Raw289
