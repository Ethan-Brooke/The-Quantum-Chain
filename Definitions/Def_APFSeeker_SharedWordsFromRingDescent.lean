/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromRingDescent
title: The Seeker's shared words from his side-tree file RingDescent, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file RingDescent.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.RingTest.D, Seeker.RingTest.J, Seeker.RingTest.readD, Seeker.RingTest.rev.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee


set_option autoImplicit false
namespace Seeker.RingTest

open APFPaper5.K1.SideAndRing
abbrev D := Bool × Bool
def readD (s : St) : D := (s.2 3, s.2 7)
def J (u : D) : D := (!u.2,u.1)
def rev (u : D) : D := (!u.1,!u.2)
end Seeker.RingTest

