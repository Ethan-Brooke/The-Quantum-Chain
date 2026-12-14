/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheSourceForOrientedSquareReadings
title: Source in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Source143.lean and its original source and build records.
statement: Original room at launch and at service, followed by every book entry and the entire mark memory at the two cuts of the earlier five-post-pickup-tick test.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_square_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Source143

open APFOne APFOne.Quarter APFPaper1.Continuation

open Trial143 (launch serviceEnd finish entries)

open PlanarTrial142 (mid)

/-- Original room at launch and at service, followed by every book entry and the
entire mark memory at the two cuts of the earlier five-post-pickup-tick test. -/
noncomputable def observed (L : LinksQ) (b : Bool) (k : Fin 2) :=
  (((launch L b).1.1,(launch L b).2), ((serviceEnd L k).1.1,(serviceEnd L k).2),
   entries (mid (serviceEnd L k)),entries (finish L k))

end Seeker.Source143
