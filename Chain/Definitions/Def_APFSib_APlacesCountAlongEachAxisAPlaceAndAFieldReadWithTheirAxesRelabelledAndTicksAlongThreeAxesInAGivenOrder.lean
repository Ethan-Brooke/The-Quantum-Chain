/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_APlacesCountAlongEachAxisAPlaceAndAFieldReadWithTheirAxesRelabelledAndTicksAlongThreeAxesInAGivenOrder
title: A place's count along each axis, a place and a field read with their axes relabelled, and ticks along three
 axes in a given order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:32 Pacific: "Keep pushing on the loose threads here". The thread: the
 round's order of axes (second, third, then first), named as a choice in Sib 518 and 519.
status: DEFINITIONS; research, record 196.
statement: (1) coord: a place's count along each axis. (2) ofCoord: the place with given counts. (3) relabelP: a
 place read with its axes relabelled by a permutation: its count along the axis pi j is its old count along j.
 (4) relabelF: a field read with its axes relabelled. (5) orderRound a b c: ticks of the grid along axis a, then b,
 then c (roundTicks is orderRound 1 2 0).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARoundOfTicksAsMovesOnTheEightBodyDiagonalsTheMoveAlongEachTheWeightedSumOfTheMovesAndTheThreePauliMapsOnAWaysTwoParts
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace APFSib.AxisOrder

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. A place's count along each axis. -/
def coord (p : V3) : Fin 3 → ℤ
  | 0 => p.x
  | 1 => p.y
  | 2 => p.z

/-- 2. The place with given counts. -/
def ofCoord (f : Fin 3 → ℤ) : V3 := ⟨f 0, f 1, f 2⟩

/-- 3. A place read with its axes relabelled: its count along the axis π j is its old count along j. -/
def relabelP (π : Equiv.Perm (Fin 3)) (p : V3) : V3 := ofCoord (fun j => coord p (π.symm j))

/-- 4. A field read with its axes relabelled. -/
def relabelF (π : Equiv.Perm (Fin 3)) (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ (relabelP π.symm p)

/-- 5. Ticks of the grid along axis a, then b, then c. -/
def orderRound (a b c : Fin 3) (ψ : V3 → Num4) : V3 → Num4 := tickField c (tickField b (tickField a ψ))

end APFSib.AxisOrder
