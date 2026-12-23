/-
name: APFBuilder_TheInterchangeOfTwoRingsAsAHoldOfTheContext
title: The interchange of two rings as a hold of the context
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Auditor 297's question whether the rules on file carry the interchange of one occupant's two headings; research, under record 196.
status: definitions only.
statement: in words.
 interchange: rings j and k change places, and no ring is knocked.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill

set_option autoImplicit false

namespace APFBuilder.InterchangeOnTheOccupant

open APFPaper1.Continuation APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

/-- the interchange of rings `j` and `k`, as a hold of the context -/
def interchange {g : ℕ} (j k : Fin (g + 1)) : Hold (g + 1) := ⟨Equiv.swap j k, fun _ => false, fun _ => false⟩

end APFBuilder.InterchangeOnTheOccupant
