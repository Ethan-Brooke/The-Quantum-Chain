/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_TheRingsOfAFamilyOfRingsOnHeadingsThatLieOnOneHeadingEachReadAsAContextOfOneRing
title: The rings of a family of rings on headings that lie on one heading, each read as a context of one ring
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:01: "Yes", to this seat's question of 19:58 (type the per-heading reading
 and check whether the master's ends for contexts of any number of rings apply to it). Used: a family of rings on
 headings (this packet's eighteenth definition file); a family of contexts of any number of rings
 (APFOccupant.AnyRings: FamilyN). Basis line: built against master 76b2c9b, BASIS 58; no counted end imports it.
status: SUPPLIED definition; nothing here is an input or a claim.
statement: onHeading (a family of rings on headings, its rings on one heading kept, each read as a context of one
 ring).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_GPrimeTheOccupantsContextInTheOneWorldAHeldRingForEachWayAFamilyOfHeldRingsCountedByWayAndEachHeadingsPartsOfOneParity

set_option autoImplicit false

namespace APFSib.MobiusOccupant.PerHeading

open APFOccupant.AnyRings

/-- 1. The rings of a family of rings on headings that lie on one heading, each read as a context of one ring. -/
def onHeading (k : Fin 2) (fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) : FamilyN 1 :=
  (fam.filter fun m => m.1 = k).map fun m => fun _ => m.2

end APFSib.MobiusOccupant.PerHeading
