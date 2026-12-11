/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromHeld94
title: The Seeker's shared words from his side-tree file Held94, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file Held94.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Held094.RingState, Seeker.Held094.bits94, Seeker.Held094.memory94.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Mathlib.Data.Fin.VecNotation


set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation
open APFMark.Inside
open APFPaper5.K1.SideAndRing (held)
open Seeker.Contact (Memory)






namespace Seeker.Held094

abbrev RingState := APFPaper5.K1.SideAndRing.St
/-- The side and eight ring states of each original modulator occupy its
    original nine off-list cells. Both listed cells start marked. -/
def bits94 (x y : RingState) : Fin 18 → Bool :=
  ![x.1,x.2 0,x.2 1,x.2 2,x.2 3,x.2 4,x.2 5,x.2 6,x.2 7,
    y.1,y.2 0,y.2 1,y.2 2,y.2 3,y.2 4,y.2 5,y.2 6,y.2 7]
def memory94 (x y : RingState) : Memory :=
  (fun _ => marked,fun j => normal (bits94 x y j))
end Seeker.Held094


