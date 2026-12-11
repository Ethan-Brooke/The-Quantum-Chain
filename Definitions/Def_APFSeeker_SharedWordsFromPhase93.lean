/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromPhase93
title: The Seeker's shared words from his side-tree file Phase93, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file Phase93.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Phase093.fromOpposed93, Seeker.Phase093.opposed93.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromSumReading508
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3


open APFOccupant.Sum508






namespace Seeker.Phase093

/-- The two original off-diagonal complex entries surviving the home writer. -/
def opposed93 (j : TwoWays.Joint2) : Vec 2 := fun i =>
  if i = 0 then ⟨j.1.y,j.1.z⟩ else ⟨j.2.r,j.2.x⟩
def fromOpposed93 (v : Vec 2) : TwoWays.Joint2 :=
  (⟨0,0,(v 0).re,(v 0).im⟩,⟨(v 1).re,(v 1).im,0,0⟩)
end Seeker.Phase093

