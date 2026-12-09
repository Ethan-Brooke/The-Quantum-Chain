/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, carried in tree form from Sib's file, 2026-12-08; not gated, not reviewed)
name: APFSib_TheSumOfAPlacesCoordinatesARunOfTicksAlongListedAxesThroughLinksAndTheFarPlaceOneStepAheadAlongEachListedAxis
title: Sib's definitions of her 252, word for word: the sum of a place's coordinates; a run of ticks along listed axes through links, first tick first; and the far place, one step ahead along each listed axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's AraiCheck/EveryTickWordSpreads.lean (sha256 ad14bdf62622b7af…), with her MSG 252. The
 author to this seat, 2026-12-08 11:54 Pacific: "is there more work from Her and seeker that should join the tree?",
 and his test of 07:44, that a row joins if it adds nothing to the 39. Her three definitions are carried word for
 word; her theorems are in the theorem file of this row.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words. 1. sm p: the sum of a place's coordinates. 2. runTicks L l psi: ticks along the listed axes, each
 through the links on its axis, first tick first. 3. far l p: one step ahead from p along each listed axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.EveryTickWordSpreads

/-- The sum of a place's coordinates. -/
def sm (p : V3) : ℤ := p.x + p.y + p.z

/-- A run of ticks along the listed axes, through links `L`, first tick first. -/
def runTicks (L : Fin 3 → V3 → ZMod 4) : List (Fin 3) → (V3 → Num4) → (V3 → Num4)
  | [], ψ => ψ
  | k :: l, ψ => runTicks L l (tickThrough k (L k) ψ)

/-- The far place: one step ahead along each listed axis. -/
def far : List (Fin 3) → V3 → V3
  | [], p => p
  | k :: l, p => far l (ahead k p)

end APFSib.EveryTickWordSpreads
