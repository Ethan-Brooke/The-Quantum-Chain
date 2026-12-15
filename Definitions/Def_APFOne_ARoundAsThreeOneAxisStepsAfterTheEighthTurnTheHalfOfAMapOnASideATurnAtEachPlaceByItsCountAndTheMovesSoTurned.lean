/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 755; research, record 196)
name: APFOne_ARoundAsThreeOneAxisStepsAfterTheEighthTurnTheHalfOfAMapOnASideATurnAtEachPlaceByItsCountAndTheMovesSoTurned
title: A round as three one-axis steps after the eighth turn: the half of a map on a side, a turn at each place by
 its count, and the moves so turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 14:38 Pacific: "Can we formalize this".
status: DEFINITIONS; research rows under record 196.
statement: (1) addN: two numbers added part by part. (2) plusMap: a number plus c times a map's value on it, twice
 the map's half on side c. (3) stepAxis: a step along one axis in a map's frame, doubled. (4) sigXn: minus sigX. (5)
 placeCount: a place's three coordinates summed. (6) turnBy: the knock taken n times, n modulo four. (7) turnedMove: a
 move turned by its diagonal's count. (8) sumTurned: the eight turned moves summed with weights.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARoundOfTicksAsMovesOnTheEightBodyDiagonalsTheMoveAlongEachTheWeightedSumOfTheMovesAndTheThreePauliMapsOnAWaysTwoParts
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

namespace APFOne.RoundWalk

/-- 1. Two numbers added part by part. -/
def addN (a b : Num4) : Num4 := ⟨a.r + b.r, a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- 2. A number and `c` times a map's value on it: twice the half of the map on side `c` (one or minus one). -/
def plusMap (c : ℤ) (G : Num4 → Num4) (q : Num4) : Num4 :=
  ⟨q.r + c * (G q).r, q.x + c * (G q).x, q.y + c * (G q).y, q.z + c * (G q).z⟩

/-- 3. A step along one axis in a map's frame, doubled: the map's plus half of the field behind comes ahead, and
its minus half of the field ahead comes behind. -/
def stepAxis (k : Fin 3) (G : Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  addN (plusMap 1 G (ψ (behind k p))) (plusMap (-1) G (ψ (ahead k p)))

/-- 4. The third map turned over: `-sigX`. -/
def sigXn (q : Num4) : Num4 := ⟨-q.y, -q.z, -q.r, -q.x⟩

/-- 5. A place's count: its three coordinates summed. -/
def placeCount (p : V3) : ℤ := p.x + p.y + p.z

/-- 6. The knock taken `n` times, `n` read modulo four. -/
def turnBy (n : ℤ) (q : Num4) : Num4 := APFSib.Links.iTurn^[(n % 4).toNat] q

/-- 7. A move along a body diagonal, turned by its diagonal's count: the move as it reads after a turn at each
place by that place's count. -/
def turnedMove (sx sy sz : Bool) (q : Num4) : Num4 := turnBy (sgn sx + sgn sy + sgn sz) (roundMove sx sy sz q)

/-- 8. The eight turned moves summed part by part, each weighted. -/
def sumTurned (w : Bool → Bool → Bool → ℤ) (q : Num4) : Num4 :=
  ⟨bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (turnedMove sx sy sz q).r,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (turnedMove sx sy sz q).x,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (turnedMove sx sy sz q).y,
    bsum fun sx => bsum fun sy => bsum fun sz => w sx sy sz * (turnedMove sx sy sz q).z⟩

end APFOne.RoundWalk
