/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromWriterBoundary
title: The Seeker's shared words from his side-tree file WriterBoundary, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file WriterBoundary.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions APFOne.WriterBoundary.ServesAt, APFOne.WriterBoundary.addField.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromFirstPairRecord
import Definitions.Def_APFSeeker_SharedWordsFromRetarget
import Definitions.Def_APFSeeker_SharedWordsFromServingMotion
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter
import Definitions.Def_APFSeeker_SharedWordsFromRelativeProbe


set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.WriterBoundary

def addField (F R : JField) : JField := fun p q => TwoWays.jadd (F p q) (R p q)
/-- Full task at the original raw cut and named finish, for the original
writer/keeper word, with the complete distinction supports and address set. -/
def ServesAt (C : NNReal) (hr : Respects C) (x cut : St gTwo) : Prop :=
  let server := FirstPairRecord.fullProtocol site
  let y := ServingMotion.finish cut
  server.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
  step gTwo gTwo (writer site) x cut ∧ Executes step server.val.2 x y ∧ InClass C gTwo x server.val ∧
  server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
  (∀ D : Dist gTwo, supportOf gTwo server D = supportOf gTwo (pKeepTwo site) D) ∧
  resource gTwo server.val = resource gTwo (pKeepTwo site).val ∧ calibration gTwo (resource gTwo server.val) = 3
end APFOne.WriterBoundary
