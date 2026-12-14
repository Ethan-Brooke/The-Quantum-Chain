/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_ThePlaceMovedOneAlongAnAxisAStateOfTheGridWorldMovedOnePlaceAndAFragmentAndAWordMovedWithIt
title: A place moved one along an axis; a state of the grid world moved one place; a fragment and a word moved with
 it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16: "Do both", to this seat's question of 20:16 (row 540 with places as
 positions, then the joint field; or the builder's two eight-marks questions). Used: the grid world
 (APFPaper6.MarkGrid: St, Rc, Fr, ahead, behind); words (APFPaper1.Continuation: Word, WordFrom). Basis line:
 built against master 76b2c9b, BASIS 58; no counted end imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: movePlace (a place one along an axis, with it or against it), moveRc (a record moved with its place),
 moveSt (a state moved one place: what was at each place, and each record, now one place on), moveFr (a reading or
 a making at the moved place; a tick as it is), moveWord and moveWordFrom (a word moved fragment by fragment).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFSib.MobiusOccupant.MovedGrid

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. A place moved one along an axis: ahead with it (true), behind against it (false). -/
def movePlace (h : Fin 3 × Bool) (p : V3) : V3 := if h.2 then ahead h.1 p else behind h.1 p

/-- 2. A record moved with its place. -/
def moveRc (h : Fin 3 × Bool) (r : Rc) : Rc := (movePlace h r.1, r.2.1, r.2.2)

/-- 3. A state of the grid world moved one place: what was at each place, and each record, is now one place on. -/
def moveSt (h : Fin 3 × Bool) (x : St) : St :=
  (fun r => x.1 (moveRc (h.1, !h.2) r), fun p => x.2 (movePlace (h.1, !h.2) p))

/-- 4. A fragment moved: a reading or a making at the moved place; a tick as it is. -/
def moveFr (h : Fin 3 × Bool) : {g g' : Fin 3} → Fr g g' → Fr g g'
  | _, _, .rd p k s => .rd (movePlace h p) k s
  | _, _, .mk p k s => .mk (movePlace h p) k s
  | _, _, .tick k => .tick k

/-- 5. A word moved, fragment by fragment. -/
def moveWord (h : Fin 3 × Bool) : {g g' : Fin 3} → Word Fr g g' → Word Fr g g'
  | _, _, .nil g => .nil g
  | _, _, .cons f w => .cons (moveFr h f) (moveWord h w)

/-- 6. A word from a context, moved. -/
def moveWordFrom (h : Fin 3 × Bool) {g : Fin 3} (w : WordFrom Fr g) : WordFrom Fr g := ⟨w.1, moveWord h w.2⟩

end APFSib.MobiusOccupant.MovedGrid
