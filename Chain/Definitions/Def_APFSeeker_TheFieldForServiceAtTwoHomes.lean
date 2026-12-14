/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheFieldForServiceAtTwoHomes
title: Field in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Field145.lean and its original source and build records.
statement: The two native guard questions as predicates of the actual field at the cut.
-/
import Theorems.Thm_APFSeeker_the_records_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.OwnerTest141 (dest probe runIff)

open Seeker.Owner145

open Seeker.Fibers145

open Seeker.Pair083 (named83)

namespace Seeker.Field145

/-- The two native guard questions as predicates of the actual field at the cut. -/
def fieldReads (field : TwoWaysGrid.JField) (far : Bool) : Prop :=
  if far then TwoWaysGrid.openAt true dest true field
  else TwoWaysGrid.gainPair false (field site site) ≠ TwoWaysGrid.zeroJ

end Seeker.Field145
