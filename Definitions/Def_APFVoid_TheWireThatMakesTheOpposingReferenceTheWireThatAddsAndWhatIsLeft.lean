/-
name: APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft
title: The wire that makes the opposing reference, the wire that adds, and what is left
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. refSlots, balance: the wire that keeps the sum and makes the opposing reference.
 2. signedTap, digit, addSlots, addWire: signed addition of two ports, with a port for what is carried.
 3. residual, balanced, result: what is left, as an array and as the state of the room.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart

set_option autoImplicit false

namespace Astra.Cancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Test231 (allOf)

open APFSib.JointSheets APFSib.TwoSums

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

-- The original meet leaves both X+Y and X-Y. Their sum is twice X.

def refSlots (n : ℕ) (i j : Fin 2) : Expr :=
  match n with
  | 0 => tap 0 i j
  | 1 => tap 1 i j
  | 2 => .beside (tap 1 i j) (tap 3 i j)
  | 3 => .beside (tap 0 i j) (tap 2 i j)
  | _ => .blank

def balance := layout refSlots

def signedTap (pos : Bool) (n : ℕ) (i j : Fin 2) : Expr :=
  let a := tap n i j
  let b := tap (n+1) i j
  if pos then allOf a (.cross b) else allOf b (.cross a)

def digit (pos carry : Bool) (i j : Fin 2) : Expr :=
  let a := signedTap pos 0 i j
  let b := signedTap pos 2 i j
  if carry then allOf a b else
    allOf (.beside a b) (.cross (.beside (signedTap (!pos) 0 i j) (signedTap (!pos) 2 i j)))

def addSlots (n : ℕ) : Four :=
  match n with
  | 0 => digit true false
  | 1 => digit false false
  | 2 => digit true true
  | 3 => digit false true
  | _ => fun _ _ => .blank

def addWire := layout addSlots

def residual (o : Bool) (A : JointM) := turned o A - knockFirst A

def balanced (o : Bool) (s : Room) := runAt balance (sumRoom o s)

def result (o : Bool) (s : Room) := runAt addWire (balanced o s)

end Astra.Cancel316
