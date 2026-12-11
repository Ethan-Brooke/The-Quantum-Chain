/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromCornerScalar
title: The Seeker's shared words from his side-tree file CornerScalar, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file CornerScalar.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions APFOne.CornerScalar.field, APFOne.CornerScalar.joint, APFOne.CornerScalar.num, APFOne.CornerScalar.state.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld


set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.CornerScalar

def num (n : ℤ × ℤ) (a : Num4) : Num4 := TwoWays.cmul n.1 n.2 a
def joint (n : ℤ × ℤ) (J : TwoWays.Joint2) : TwoWays.Joint2 := (num n J.1,num n J.2)
def field (n : ℤ × ℤ) (F : JField) : JField := fun p q => joint n (F p q)
def state (n : ℤ × ℤ) {g : Ctx} (x : St g) : St g := ((x.1.1,field n x.1.2),x.2)
end APFOne.CornerScalar

