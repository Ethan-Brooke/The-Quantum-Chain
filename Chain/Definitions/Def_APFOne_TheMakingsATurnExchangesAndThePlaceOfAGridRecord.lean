/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheMakingsATurnExchangesAndThePlaceOfAGridRecord
title: The grid's fragments with the makings of one way and of the tie at one place exchanged, and the place of a grid record and of a grid fragment
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:49 Pacific: "Get the open items and leave a note for sib- let's get this
 fully baked and save on hard drive". The two open items of this seat's pass 228: whether a turn keeps what
 can follow, and whether a record of the grid can serve as a link between two places. A direction. No
 ruling. Def_APFPaper6_TheTieAsAWord (Fr, runs, kf, wayRec, pairRec).
status: SUPPLIED definitions on the grid's own fragments and records. Nothing is added to the one world.
statement: in words.
 1. exchangeAt w p f: the fragment f, with the side of a making by way w at place p exchanged, and the side
    of a making of the tie at p exchanged; every other fragment as it was.
 2. placeOfRec: the one place a grid record speaks of.
 3. placeOfFr: the place a reading or making fragment acts at; a tick has none.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TheLink

open APFPaper6.TiedGrid

/-- 1. The makings of way `w` and of the tie at place `p` with their sides exchanged. -/
def exchangeAt (w : Bool) (p : V3) : {g h : Ctx} → Fr g h → Fr g h
  | _, _, .rd c w' p' s => .rd c w' p' s
  | _, _, .rdPair c p' u => .rdPair c p' u
  | _, _, .mk c w' p' s => .mk c w' p' (if w' = w ∧ p' = p then !s else s)
  | _, _, .mkPair c p' u => .mkPair c p' (if p' = p then !u else u)
  | _, _, .tick1 c => .tick1 c
  | _, _, .tick2 c => .tick2 c

/-- 2. The one place a grid record speaks of. -/
def placeOfRec : Rc → V3
  | Sum.inl r => r.2.1
  | Sum.inr r => r.1

/-- 3. The place a reading or making fragment acts at; a tick has none. -/
def placeOfFr : {g h : Ctx} → Fr g h → Option V3
  | _, _, .rd _ _ p _ => some p
  | _, _, .rdPair _ p _ => some p
  | _, _, .mk _ _ p _ => some p
  | _, _, .mkPair _ p _ => some p
  | _, _, .tick1 _ => none
  | _, _, .tick2 _ => none

end APFOne.TheLink
