/-
name: APFSib_TheFourOutputsOfTheTwoModulatorsAndTwoStatesAtRest
title: The four outputs of the two modulators, and two states at rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. outsOf: marks 3 and 7 of each ring. rest: the two states, the second ring's rests a half turn apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Definitions.Def_APFBuilder_K1OnHeldRingsHoldsThatKeepATableWithSignsTheRecordsAnOutputNeedsAndAnOutputReadAgainstOneMoreRing

set_option autoImplicit false

namespace APFSib.TheOccupantOnFile

open LawsOfForm APFMark.Inside APFOne APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

/-- The four outputs of the two modulators of the context on file: marks 3 and 7 of each ring (cells 4 and 8, 13 and
17). -/
def outsOf (z : APFMark.Listed.St (1, 17)) : Outs 2 := fun p =>
  value (z.2 (if p.1 = 0 then (if p.2 then 8 else 4) else (if p.2 then 17 else 13)))

/-- Both rings with their input marked, the first at rest with marks 2, 5 and 6 drawn; the second at rest with marks 2, 5
and 6 drawn (`over = false`), or a half turn on, with marks 1, 3 and 7 drawn (`over = true`). -/
def rest (over : Bool) : APFMark.Listed.St (1, 17) :=
  (fun _ => Form.blank, fun j => normal (decide (j.val ∈ [0, 3, 6, 7, 9]) ||
    (if over then decide (j.val ∈ [11, 13, 17]) else decide (j.val ∈ [12, 15, 16]))))

end APFSib.TheOccupantOnFile
