/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_SibsFluxClosureLinksOnTheGridAsQuarterTurnCountsTheLoopCountOfASquareAndTheFluxOutOfAUnitCube
title: Sib's flux closure, its definitions in tree form, self-contained: links on the grid as counts of quarter turns,
 one for each axis and place; the loop count of a square; and the flux out of a unit cube
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 08:47 Pacific: "Check the secret work also, it's cool",
 read by this seat as Sib's MSG 237 (08:45) on Paper 30's tubes and W-04. A direction; not a ruling. Sib's check file
 TubeCheck/FluxClosure.lean (d09d704a…fabfb, in her package sib_tube_form_flux_closure_check, 03ac4be8…), built at
 this seat with her results. Her fluxOut is carried word for word. The links and the loop count are written out here
 as the tree's LinksQ and loopCount are (the loop-count definition file, items 0 and 1), so that this file imports
 nothing of the link variants; a check beside the tree shows the two loop counts agree.
status: SUPPLIED definitions, no claim. They say nothing of which links the world has.
statement: definitions only, and no claim: LinksQ, loopCount, fluxOut.
note: Beside the chain. No link assignment is chosen here; W-04 is not used. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFOne.SibsFluxClosure

/-- Links on the grid: a count of quarter turns for each axis and place. -/
abbrev LinksQ : Type := Fin 3 → V3 → ZMod 4

/-- The loop count of the square at `q` spanned by the axes `k` and `k'`. -/
def loopCount (L : LinksQ) (k k' : Fin 3) (q : V3) : ZMod 4 :=
  L k q + L k' (ahead k q) - L k (ahead k' q) - L k' q

/-- The flux out of the unit cube at `q`: each face's loop count on its far side less on its near side. -/
def fluxOut (L : LinksQ) (q : V3) : ZMod 4 :=
  (loopCount L 0 1 (ahead 2 q) - loopCount L 0 1 q) +
  (loopCount L 1 2 (ahead 0 q) - loopCount L 1 2 q) +
  (loopCount L 2 0 (ahead 1 q) - loopCount L 2 0 q)

end APFOne.SibsFluxClosure
