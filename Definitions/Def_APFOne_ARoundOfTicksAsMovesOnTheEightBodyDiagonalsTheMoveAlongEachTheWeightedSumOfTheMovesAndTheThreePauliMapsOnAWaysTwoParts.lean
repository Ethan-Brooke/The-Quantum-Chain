/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 754; research, record 196)
name: APFOne_ARoundOfTicksAsMovesOnTheEightBodyDiagonalsTheMoveAlongEachTheWeightedSumOfTheMovesAndTheThreePauliMapsOnAWaysTwoParts
title: A round of ticks as moves on the eight body diagonals: the move along each, the weighted sum of the moves,
 and the three Pauli maps on a way's two parts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 12:00 Pacific: "Yes", to type the exact parts of NOTE pass 753.
status: DEFINITIONS; research rows under record 196.
statement: (1) sgn: a side as one or minus one. (2) roundMove: a move along a body diagonal, the relay and the part on
 the move's side, on the second axis, the third and the first. (3) roundPlace: the place a move goes to. (4)
 roundTicks: a round of ticks on the whole field with no links. (5) bsum: a sum over the two sides. (6) sumMoves: the
 eight moves summed part by part with weights. (7) sigZ, sigYn and sigX: the three maps on a way's two parts. (8)
 scaleN: a number scaled by a whole number.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

namespace APFOne.RoundWalk

/-- 1. The sign of a side: with the axis one, against it minus one. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- 2. A round's move along a body diagonal: three ticks, on the second axis, the third and the first, each
the relay and then the part on the side the move goes. -/
def roundMove (sx sy sz : Bool) (q : Num4) : Num4 :=
  partOn sx (relay (partOn sz (relay (partOn sy (relay q)))))

/-- 3. The place a round's move goes to: one step along each axis, on its side. -/
def roundPlace (sx sy sz : Bool) (p : V3) : V3 := ⟨p.x + sgn sx, p.y + sgn sy, p.z + sgn sz⟩

/-- 4. A round of ticks on the whole field, with no links: along the second axis, the third, then the first. -/
def roundTicks (ψ : V3 → Num4) : V3 → Num4 := tickField 0 (tickField 2 (tickField 1 ψ))

/-- 5. A sum over the two sides. -/
def bsum (f : Bool → ℤ) : ℤ := f true + f false

/-- 6. The eight moves summed part by part, each weighted. -/
def sumMoves (w : Bool → Bool → Bool → ℤ) (q : Num4) : Num4 :=
  ⟨bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (roundMove sx sy sz q).r,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (roundMove sx sy sz q).x,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (roundMove sx sy sz q).y,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (roundMove sx sy sz q).z⟩

/-- 7. The three maps on a way's two parts, read as complex numbers a = r + ix and b = y + iz: `sigZ` turns
the second part over, `sigYn` takes (a, b) to (ib, -ia), and `sigX` exchanges the two. -/
def sigZ (q : Num4) : Num4 := ⟨q.r, q.x, -q.y, -q.z⟩
def sigYn (q : Num4) : Num4 := ⟨-q.z, q.y, q.x, -q.r⟩
def sigX (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

/-- 8. A number scaled by a whole number, part by part. -/
def scaleN (c : ℤ) (q : Num4) : Num4 := ⟨c * q.r, c * q.x, c * q.y, c * q.z⟩

end APFOne.RoundWalk
