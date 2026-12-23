/-
name: APFVoid_TheWireThatReadsTheHeadingOfTheSourceProductAndTheQuestionThatAsksForIt
title: The wire that reads the heading of the source product, and the question that asks for it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. signGate, extremum, gate, component, threshold: the gates that find an extreme of either part of the product.
 2. commonWire, closed, resultWord: the wire, the state it leaves, and the word that forms the sum and runs it.
 3. head, fromSigns, axis, addr, probe: the heading, its value from the signs, its four values, and the question for each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
import Definitions.Def_APFVoid_TheTwoSumsAsArraysAndOneSourceForEachProduct
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart
import Theorems.Thm_APFVoid_whatever_reads_the_two_sums_alike_for_every_source_reads_only_the_source_product_and_the_mixed_sum_holds_just_that

set_option autoImplicit false

namespace Astra.SumDetector316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead tap slot see runAt wireAt port asInt)

open Seeker.Test231 (allOf)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

-- The two sum rails at each position store +2 or -2; two zero codes are possible.

def signGate (neg : Bool) (i j : Fin 2) : Expr :=
  if neg then allOf (tap 1 i j) (.cross (tap 0 i j))
  else allOf (tap 0 i j) (.cross (tap 1 i j))

def extremum (neg : Bool) (n : ℤ) := n = (if neg then -2 else 2)

def gate (imag neg : Bool) : Expr :=
  if imag then allOf (signGate neg 0 1) (signGate neg 1 0)
  else allOf (signGate neg 0 0) (signGate (!neg) 1 1)

def component (z : GaussianInt) (imag : Bool) := if imag then z.im else z.re

def threshold (neg : Bool) : ℤ := if neg then -4 else 4

def commonWire : Lead :=
  (fun _ => .cross .blank, fun j =>
    gate (decide (j.val % 4 ≥ 2)) (decide (j.val % 2 = 1)))

def closed (o : Bool) (s : Room) := runAt commonWire (sumRoom o s)

def resultWord (w : Local) (o : Bool) := (made w o).append (wireAt commonWire)

def head (s : Room) := productReading (SumCommon316.sum false (joint s.2))

def addr (i n : Bool) : Fin 18 := if i then (if n then 3 else 2) else (if n then 1 else 0)

def probe (i n : Bool) := Astra.RawCrossed316.query (addr i n)

def fromSigns (p q : Signs) := productReading (SumCommon316.sum false
  (pairM (Seeker.Meet317.valNum p) (Seeker.Meet317.valNum q)))

def axis (i n : Bool) : GaussianInt :=
  if i then ⟨0,threshold n⟩ else ⟨threshold n,0⟩

end Astra.SumDetector316
