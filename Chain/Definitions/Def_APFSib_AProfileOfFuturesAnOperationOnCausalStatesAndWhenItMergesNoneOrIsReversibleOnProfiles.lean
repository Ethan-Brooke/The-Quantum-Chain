/-
APF Foundation Ledger — definitions DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_AProfileOfFuturesAnOperationOnCausalStatesAndWhenItMergesNoneOrIsReversibleOnProfiles
title: A profile of futures, an operation on causal states, and when it merges none or is reversible on profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:07: "Proceed", after his 15:54 "A a, B a" on this seat's tee-up of 15:38
 (Call A: record 115 on the whole zero-key interval; Call B: a reversal is read on B01 physical states). The bridge
 between the predictor's causal states and B01's physical states was offered at 14:44 and named in Sib 608.
status: definitions only, on any machine (a set of moves acting on states, and a reading).
statement: in words.
 1. futureProfile step read x: the set of pairs (word, answer) such that the word run from x reads that answer. Two
    states have the same profile exactly when they have one future (the theorem file). This is the profile of B01's
    first sentence for the word-and-reading continuations of the machine.
 2. RespectsFutures f: f takes states with one future to states with one future.
 3. onCausal f h: the operation f made on causal states, where it respects futures.
 4. MergesNone f h: the operation on causal states is one to one: no two futures are made one.
 5. ReversibleOnProfiles f h: the operation on causal states has an inverse on both sides (Call B (a)'s reading).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings

set_option autoImplicit false

namespace APFSib.Profiles

open APFSib.Predictor

variable {A S O : Type}

/-- 1. The profile of futures: the pairs (word, answer) that the word run from `x` reads. -/
def futureProfile (step : A → S → S) (read : S → O) (x : S) : List A × O → Prop :=
  fun p => read (run step p.1 x) = p.2

/-- 2. The operation takes states with one future to states with one future. -/
def RespectsFutures (step : A → S → S) (read : S → O) (f : S → S) : Prop :=
  ∀ x y, SameFuture step read x y → SameFuture step read (f x) (f y)

/-- 3. The operation made on causal states. -/
def onCausal (step : A → S → S) (read : S → O) (f : S → S) (h : RespectsFutures step read f) :
    CausalState step read → CausalState step read :=
  Quotient.map f h

/-- 4. It makes no two futures one. -/
def MergesNone (step : A → S → S) (read : S → O) (f : S → S) (h : RespectsFutures step read f) : Prop :=
  Function.Injective (onCausal step read f h)

/-- 5. It has an inverse on causal states, on both sides. -/
def ReversibleOnProfiles (step : A → S → S) (read : S → O) (f : S → S) (h : RespectsFutures step read f) : Prop :=
  ∃ g : CausalState step read → CausalState step read,
    Function.LeftInverse g (onCausal step read f h) ∧ Function.RightInverse g (onCausal step read f h)

end APFSib.Profiles
