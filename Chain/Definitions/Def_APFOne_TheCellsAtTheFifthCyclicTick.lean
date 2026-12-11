/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheCellsAtTheFifthCyclicTick
title: The cells at the fifth cyclic tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_076 (2026-12-08 18:37 Pacific),
 package seeker_076_fifth_tick_and_row_phase.zip (sha256
 43b3962bdfc5f77eb1def327a37b0ea62366aa5bcb145fd65be79c549c36bbaf), this file's code sha256
 37dfcb3d0edfe5a4ea5937118cd1dc5cbc057c6cf553cca9981fbd40cac1fab4; matched at Sib's seat (Sib 273, section 1). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 512.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. place z is the cell (-1, 0, z); fly n q v is what n cyclic ticks leave from v held
 alone at q; stage n j is the joint field after n ticks; slot and mix read and combine the two slots.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
/-
The fifth tick in the original cyclic second leg. The input is a held
opposed pair. Every field is evaluated on the unmasked native word.
-/
import Definitions.Def_APFOne_TheTwoIncomingCellsOnTheSixthCyclicTickOfTheJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFPaper6.MarkGrid (onlyAt)
open APFSib.EveryTickWordSpreads (runTicks)
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome APFOne.OpposedHome
open APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples
namespace APFOne.FifthCyclicTick

def place (z : ℤ) : V3 := ⟨-1,0,z⟩
def fly (n : ℕ) (q : V3) (v : Num4) : Num4 :=
  runTicks tubeLinks (cycleFrom 0 n) (onlyAt home v) q
def stage (n : ℕ) (j : Joint2) : JField :=
  along false (cycleFrom 0 n) (onlyAtJ home home j)
def slot (lower : Bool) (x y : ℤ) : Num4 :=
  if lower then ⟨0,0,x,y⟩ else ⟨x,y,0,0⟩
def mix (x y : ℤ) (a b : Num4) : Num4 :=
  ⟨x*a.r+y*b.r,x*a.x+y*b.x,x*a.y+y*b.y,x*a.z+y*b.z⟩
end APFOne.FifthCyclicTick
