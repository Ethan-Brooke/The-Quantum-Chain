/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromReturnSettle
title: The Seeker's shared words from his side-tree file ReturnSettle, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file ReturnSettle.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Return.changeBoth, Seeker.Return.order, Seeker.Return.pairWire, Seeker.Return.pass, Seeker.Return.settle, Seeker.Return.settled, Seeker.Return.update.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromGateOrder
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne




open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)

open APFPaper6.TwoWaysGrid (onlyAtJ)
namespace Seeker.Return


open APFMark.Inside (readsCell firstOf secondOf firstRingWire secondRingWire firstCellIn secondCellIn Wire runWire sideAt)
open APFPaper5.K1.SideAndRing (held)

def pairWire (i : Fin 8) : Wire twoModulators.dims :=
  (fun k => .var k.val, fun j =>
    if j.val = 1+i.val then (firstRingWire firstCellIn).2 j
    else if j.val = 10+i.val then (secondRingWire secondCellIn).2 j
    else .var (2+j.val))
def changeBoth (i : Fin 8) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (pairWire i))
def update (i : Fin 8) (s : St gTwo) := act (changeBoth i) s
def pass : List (Fin 8) → Word Fr gTwo gTwo
  | [] => .nil _
  | i::is => .cons (changeBoth i) (pass is)
def settle : List (Fin 8) → St gTwo → St gTwo
  | [],s => s
  | i::is,s => settle is (update i s)
def order := GateOrder.settlingOrder ++ GateOrder.settlingOrder
def settled (s : St gTwo) := settle order s
end Seeker.Return

