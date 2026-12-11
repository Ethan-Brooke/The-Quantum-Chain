/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromModes93
title: The Seeker's shared words from his side-tree file Modes93, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file Modes93.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Modes093.combined93, Seeker.Modes093.emit93, Seeker.Modes093.family93, Seeker.Modes093.portData93, Seeker.Modes093.prepare93.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard
import Definitions.Def_APFSeeker_SharedWordsFromPhase93
import Definitions.Def_APFSeeker_SharedWordsFromPorts93
import Definitions.Def_APFSeeker_SharedWordsFromWriterBoundary
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField onlyAtJ gainPair zeroJ)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.LoadedInlet (fly)

open APFOne.WriterBoundary (addField)
open APFOccupant.Sum508
open Seeker.Ports093 Seeker.Phase093 Seeker.Dispatch

namespace Seeker.Modes093

def emit93 (r : Bool) (u : Vec 2) : JField := onlyAtJ site (port93 r) (fromOpposed93 u)
def combined93 (a b : Vec 2) := addField (emit93 false a) (emit93 true b)
def prepare93 (base : Room) (a b : Vec 2) : Room := ((base.1.1,combined93 a b),base.2)
def portData93 (x : Room) (r : Bool) := opposed93 (x.1.2 site (port93 r))
def family93 (x : Room) : List (Vec 2) := [portData93 x false,portData93 x true]
end Seeker.Modes093

