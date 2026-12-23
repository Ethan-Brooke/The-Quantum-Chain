/-
name: APFVoid_TheMarksOfTheTwoLabelsTheirCopiesTheTwoClosingTestsAndTheWordThatWritesAndReadsBackThePair
title: The marks of the two labels, their copies, the two closing tests, and the word that writes and reads back the pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. rail, mirror, flag, validE: the marks of a label, their copies, the marks tested at the close, and what they show.
 2. readBoth, finish, fromCut: the wire that copies, the state it leaves, and the word that writes, copies and tests.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs
import Theorems.Thm_APFVoid_given_only_which_member_takes_which_test_a_fixed_wire_reads_the_signs_already_there_and_writes_one_pair_of_labels_that_the_older_trial_allows

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see applyWire attach)

open Seeker.Price086 (bill86)

open Astra.RawCrossed316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def rail (m b : Bool) : Expr := .var (2 + (pin m b).val)

def mirror (m b : Bool) : Fin 18 :=
  if m then (if b then 12 else 11) else (if b then 3 else 2)

def flag (m : Bool) : Fin 18 := if m then 17 else 16

def validE (m : Bool) : Expr := .cross (eqSign (rail m false) (rail m true))

/-- Copy both pointers, including their zero values. The two terminal guards
    have fixed addresses irrespective of the measured setting and outcome. -/
def readBoth : Lead :=
  (fun _ => .cross .blank,fun j =>
    if j.val = 2 then rail false false else if j.val = 3 then rail false true
    else if j.val = 11 then rail true false else if j.val = 12 then rail true true
    else if j.val = 16 then validE false else if j.val = 17 then validE true
    else .var (2+j.val))

def finish (z : Room) (r : Bool) := runAt readBoth (record z r)

def fromCut (v : Local) (r : Bool) : Local :=
  (((v.append (wireAt (writePair r))).append (wireAt readBoth)).append (query 16)).append (query 17)

noncomputable def original := Seeker.Domain089.afterService89 Seeker.Pair083.named83

end Astra.SettingOnly316
