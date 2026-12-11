/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheTwoIncomingCellsOnTheSixthCyclicTickOfTheJoint
title: The two incoming cells on the sixth cyclic tick of the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_075 (2026-12-08 17:31 Pacific),
 package seeker_075_original_clock_two_incoming_cells_2026-12-08.zip (sha256
 f525be2fde0a89133f434be70b8158796bdf355b881aad61920a4e7c40d7ae0a), this file's code sha256
 a3d02034d86ea5371d2f782fe54ed894a3946e484f240808572402cee333a71e; matched at Sib's seat (Sib 270, section 3). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 511.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. east and west are the cells one step either side of home on the first axis; before j
 is five cyclic ticks from phase 0 on the joint held at home; lastStep is the sixth tick on the second way through
 the tube form's links; paidPart, fromCell, upper, lower and compareGain read what arrives at the writer's opposed
 slots, and from which cell.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker 075 after Sib 262–264. W-04, original second-way list 120120.
An incoming contribution is a term of the installed tick, with no added read.
-/
import Definitions.Def_APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome APFOne.OpposedHome
namespace APFOne.IncomingSix

def east : V3 := ⟨1,0,0⟩
def west : V3 := ⟨-1,0,0⟩
def before (j : Joint2) := along false (cycleFrom 0 5) (onlyAtJ home home j)
def lastStep (F : JField) := tickSecondThrough 0 (tubeLinks 0) F
def paidPart (F : JField) := gainPair false (lastStep F home home)
def fromCell (p : V3) (F : JField) := paidPart (onlyAtJ home p (F home p))
def upper (j : Joint2) := held j.1.y j.1.z 0 0
def lower (j : Joint2) := held 0 0 j.2.r j.2.x
/-- Complex multiplication by 1-i on the opposed upper slot. -/
def compareGain (j : Joint2) := held (j.1.y+j.1.z) (j.1.z-j.1.y) 0 0
end APFOne.IncomingSix
