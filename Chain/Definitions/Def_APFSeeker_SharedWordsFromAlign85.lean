/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromAlign85
title: The Seeker's shared words from his side-tree file Align85, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file Align85.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Source085.guard85, Seeker.Source085.initial85, Seeker.Source085.sync85, Seeker.Source085.wire85.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromSweep84
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant
open Seeker.FieldNetwork
namespace Seeker.Source085


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)



open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)



open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

open APFPaper6.TwoWays (Joint2)





open Seeker.Interact072




open APFOne.TicksAsWords (ticksSecond)

open APFPaper6.TwoWays (pairOf quarter jquarter singlet)

open APFOne.TurnWriter (knock)

open APFMark.Inside (knockFirst signZ)
open Seeker.Load084

/-- The mark-only fragment is fixed. The two drive cells decide whether
    to re-enter the second ring. No variable stands for grid data. -/
def guard85 : Expr := .cross (eqWire (.var 2) (.var 11))
def wire85 : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    Control.choose guard85 (knockSecondWire.2 j) (.var (2+j.val)))
def sync85 (m : Memory) : Memory := runWire twoModulators.dims wire85 m
def initial85 (m : Memory) := sync85 (stable84 m)
end Seeker.Source085

