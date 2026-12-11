/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_OpposedSlotsOfAJointAndListedTicksOnEitherWay
title: Opposed slots of a joint, and listed ticks on either way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 042a19f88804fbae363f8295343576c8adb093ce738fec66af689a7d4b0eb19c; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 508.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. held r x y z is the joint with (0, 0, r, x) on the first way and (y, z, 0, 0) on the
 second; along first l F runs the ticks of the list l on one way of the joint field F; opposedAtHome reads the
 joint's opposed slots at home.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker · W-04 tree port of the opposed slots · 8 December 2026.
The home projection is evaluated. No physical writing or choice of axis is inferred.
-/
import Definitions.Def_APFOne_SixTicksHomeOnTheTubeAndTheCyclicClock
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome
namespace APFOne.OpposedHome

def held (r x y z : ℤ) : Joint2 := (⟨0,0,r,x⟩,⟨y,z,0,0⟩)
def along (first : Bool) : List (Fin 3) → JField → JField
  | [], F => F
  | k :: l, F => along first l (if first then tickFirstThrough k (tubeLinks k) F
      else tickSecondThrough k (tubeLinks k) F)
def opposedAtHome (first : Bool) (J : Joint2) : Joint2 :=
  gainPair false (along first axes (onlyAtJ home home J) home home)
end APFOne.OpposedHome
