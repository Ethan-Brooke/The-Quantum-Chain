/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromSourceHandoff
title: The Seeker's shared words from his side-tree file SourceHandoff, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file SourceHandoff.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions APFOne.SourceHandoff.ingress, APFOne.SourceHandoff.inlet, APFOne.SourceHandoff.upstreamField, APFOne.SourceHandoff.upstreamRow.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid


open APFMark.Inside (twoModulators)

namespace APFOne.SourceHandoff

/-- An integer upstream row for the existing relay. The two inverse shifts
collect the components which the next tick sends to different neighbors. -/
def upstreamRow (k : Fin 3) (f : V3 → Num4) (p : V3) : Num4 :=
  let a := f (MarkGrid.ahead k p)
  let b := f (MarkGrid.behind k p)
  ⟨a.r + b.y, a.x + b.z, a.x - b.z, b.y - a.r⟩
def upstreamField (k : Fin 3) (F : JField) : JField := fun p q =>
  (upstreamRow k (fun r => (F p r).1) q, upstreamRow k (fun r => (F p r).2) q)
/-- The heading returns to zero after this flight. -/
def inlet (F : JField) : JField := upstreamField 1 (upstreamField 2 (upstreamField 0 F))
def ingress : Word Fr gTwo gTwo :=
  liftGrid twoModulators (.cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2)) (.nil _))))
end APFOne.SourceHandoff

