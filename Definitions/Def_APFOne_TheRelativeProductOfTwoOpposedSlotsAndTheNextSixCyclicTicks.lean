/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks
title: The relative product of two opposed slots, and the next six cyclic ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 59841502be019785aeb4cd670f5cbb7424ce5bb4d0eb8648ef4d0b8d0968cf87; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 509.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. relative j is the product of a joint's first slot with the conjugate of its second;
 openWay j i says way i has no side at the tie; leftSide and rightSide; atSix q is what the next six cyclic ticks
 leave at home; again j is the joint after them.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker · W-04 tree ports of the retained pair in 070 and the mark in 071.
The opposed projection specifies a value only. No free recorder is added.
-/
import Definitions.Def_APFOne_OpposedSlotsOfAJointAndListedTicksOnEitherWay
import Definitions.Def_APFOne_WhatCanBeFoundInTurnFromAJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFOne.SixTicksHome APFPaper1.RecordOccupant APFOne.ByTheTie
namespace APFOne.OpposedHome

def relative (j : Joint2) : ℤ × ℤ :=
  (j.1.y*j.2.r+j.1.z*j.2.x, j.1.z*j.2.r-j.1.y*j.2.x)
def openWay (j : Joint2) (i : Fin 2) := NoSide sideOfWay (foundInTurn j) theTie i
def leftSide : Two := fun i => decide (i = 0)
def rightSide : Two := fun i => decide (i = 1)
def atSix (q : Num4) : Num4 :=
  APFSib.EveryTickWordSpreads.runTicks APFOne.TheHandOfAPlace.tubeLinks (cycleFrom 0 6)
    (APFPaper6.MarkGrid.onlyAt home q) home
def again (j : Joint2) :=
  gainPair false (along false (cycleFrom 0 6) (onlyAtJ home home j) home home)
end APFOne.OpposedHome
