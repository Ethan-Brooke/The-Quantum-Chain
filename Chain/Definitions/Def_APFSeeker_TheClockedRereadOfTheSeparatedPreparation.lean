/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheClockedRereadOfTheSeparatedPreparation
title: The native reread of the preparation at its own clock and place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 and the addressed native read of the original second-way record.
status: One priced continuation at the aligned receiver.
statement: A free tick returns the second clock to the setting of the positive making. The following native reading tests exactly its existing entry.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne

namespace Seeker.Match128

def entry : TiedGrid.Rc := TiedGrid.wayRec false (0,1) source true

def probe : Word Fr gTwo (TickOrbit101.clock .second) :=
  .cons t0 (.single (.grid _ (.rd (0,1) false source true)))

end Seeker.Match128
