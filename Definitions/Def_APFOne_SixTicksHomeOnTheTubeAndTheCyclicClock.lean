/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_SixTicksHomeOnTheTubeAndTheCyclicClock
title: Six ticks home on the tube form, and the cyclic clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_074B (2026-12-08 17:14 Pacific),
 package seeker_074B_native_tree_ports_2026-12-08.zip (sha256
 455a9f723af9819a1be16281c1e29edab3826372c44e147ec19ce766c2a4fc82), this file's code sha256
 811b7fb5fe2d05c033025040ae561597307643efac7c75810d590916864f09a0; matched at Sib's seat: her tree carries the same
 bytes, published at commit 7f6ce120 (Sib 271). The Seeker asks this seat to take the clean candidates into the
 assembly with row numbers. The author to this seat, 2026-12-08 19:16 Pacific: "proceed". Row 507.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. home is the origin; axes is the free list of six ticks 0 0 1 0 0 1; readHome v is what
 that list of ticks under the tube form's links leaves at home from v held there alone; cycleFrom k n is the
 clock's word of n ticks taking the axes in turn from phase k.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
Seeker, W-04 integration candidate, 8 December 2026. After Sib 262.
Source: Builder rows 492, 497, 498. The listed word is a one-way operation.
No change to the fragments admitted by the two-way receiver.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm
import Definitions.Def_APFSib_TheSumOfAPlacesCoordinatesARunOfTicksAlongListedAxesThroughLinksAndTheFarPlaceOneStepAheadAlongEachListedAxis

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.AWaysCarrying
open APFOne.TheHandOfAPlace APFSib.EveryTickWordSpreads
namespace APFOne.SixTicksHome

def home : V3 := ⟨0,0,0⟩
def axes : List (Fin 3) := [0,0,1,0,0,1]
def readHome (v : Num4) : Num4 := runTicks tubeLinks axes (onlyAt home v) home
def cycleFrom (k : Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | n+1 => cycleFrom k n ++ [k + (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) + 1]

end APFOne.SixTicksHome
