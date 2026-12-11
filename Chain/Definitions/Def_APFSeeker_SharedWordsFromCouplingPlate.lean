/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromCouplingPlate
title: The Seeker's shared words from his side-tree file CouplingPlate, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file CouplingPlate.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Coupling.cutQ, Seeker.Coupling.motion, Seeker.Coupling.passage, Seeker.Coupling.three, Seeker.Coupling.trial, Seeker.Coupling.twiceQ.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromDispatchUnit
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks


set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)


open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
namespace Seeker.Coupling


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)

open APFSib.Links (tickSecondThrough tickThrough)

def passage (L : LinksQ) (F : JField) :=
  tickSecondThrough 0 (L 0) (tickSecondThrough 2 (L 2) (tickSecondThrough 1 (L 1) F))
def twiceQ (L : LinksQ) (F : JField) := passage L (passage L F)
def cutQ (L : LinksQ) (s : Room) : Room := shiftGrid s (twiceQ L s.1.2)
def three : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick2 (0,0))) (.cons (.grid _ (.tick2 (0,1)))
    (.cons (.grid _ (.tick2 (0,2))) (.nil _)))
def motion := three.append three
def trial := motion.append (writeServe site)
end Seeker.Coupling

