/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_ARecordAndAStateOfTheTiedGridMovedOnePlaceBothWaysTogetherAndAFragmentAndAWordMovedWithIt
title: A record and a state of the tied grid moved one place, both ways together; a fragment and a word moved with it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16: "Do both" (row 540 with places as positions, then the joint field).
 Used: the tied grid (APFPaper6.TiedGrid: Rc, St, Ctx, Fr); words (APFPaper1.Continuation); this packet's
 thirty-third definition file (movePlace). Basis line: built against master 76b2c9b, BASIS 58; no counted end
 imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: moveRcT (a way's record or the pair's, moved with its place), moveStT (a state of the tied grid moved one
 place, both ways together), moveFrT (a reading or a making at the moved place; a tick as it is), moveWordT and
 moveWordFromT (a word moved fragment by fragment).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ThePlaceMovedOneAlongAnAxisAStateOfTheGridWorldMovedOnePlaceAndAFragmentAndAWordMovedWithIt
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false

namespace APFSib.MobiusOccupant.MovedTiedGrid

open APFPaper1.Continuation APFPaper6.TurnRule3 APFSib.MobiusOccupant.MovedGrid

/-- 1. A record of the tied grid moved with its place: a way's record, or the pair's. -/
def moveRcT (h : Fin 3 × Bool) : APFPaper6.TiedGrid.Rc → APFPaper6.TiedGrid.Rc
  | Sum.inl r => Sum.inl (r.1, movePlace h r.2.1, r.2.2.1, r.2.2.2)
  | Sum.inr r => Sum.inr (movePlace h r.1, r.2.1, r.2.2.1, r.2.2.2)

/-- 2. A state of the tied grid moved one place, both ways together. -/
def moveStT (h : Fin 3 × Bool) (x : APFPaper6.TiedGrid.St) : APFPaper6.TiedGrid.St :=
  (fun r => x.1 (moveRcT (h.1, !h.2) r), fun p q => x.2 (movePlace (h.1, !h.2) p) (movePlace (h.1, !h.2) q))

/-- 3. A fragment of the tied grid moved: a reading or a making at the moved place; a tick as it is. -/
def moveFrT (h : Fin 3 × Bool) : {g g' : APFPaper6.TiedGrid.Ctx} → APFPaper6.TiedGrid.Fr g g' → APFPaper6.TiedGrid.Fr g g'
  | _, _, .rd c w p s => .rd c w (movePlace h p) s
  | _, _, .rdPair c p u => .rdPair c (movePlace h p) u
  | _, _, .mk c w p s => .mk c w (movePlace h p) s
  | _, _, .mkPair c p u => .mkPair c (movePlace h p) u
  | _, _, .tick1 c => .tick1 c
  | _, _, .tick2 c => .tick2 c

/-- 4. A word of the tied grid moved, fragment by fragment. -/
def moveWordT (h : Fin 3 × Bool) : {g g' : APFPaper6.TiedGrid.Ctx} → Word APFPaper6.TiedGrid.Fr g g' →
    Word APFPaper6.TiedGrid.Fr g g'
  | _, _, .nil g => .nil g
  | _, _, .cons f w => .cons (moveFrT h f) (moveWordT h w)

/-- 5. A word from a context of the tied grid, moved. -/
def moveWordFromT (h : Fin 3 × Bool) {g : APFPaper6.TiedGrid.Ctx} (w : WordFrom APFPaper6.TiedGrid.Fr g) :
    WordFrom APFPaper6.TiedGrid.Fr g := ⟨w.1, moveWordT h w.2⟩

end APFSib.MobiusOccupant.MovedTiedGrid
