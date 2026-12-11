/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromDispatchContact
title: The Seeker's shared words from his side-tree file DispatchContact, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file DispatchContact.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Dispatch.keys.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair


set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne
open APFOne.TicksBeforePair (site)



open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)

open APFPaper6.TwoWaysGrid (onlyAtJ)

namespace Seeker.Dispatch


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







noncomputable abbrev keys := resource gTwo (pKeepTwo site).val
end Seeker.Dispatch

