/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TheWholeWorldTurnedThreeHalfTurnsAndAThirdTurnOfTwoCopiesInSpace
title: The whole world turned: three half turns and a third turn, of two copies in space
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:56: "Your one sentence sure sounds like Möbius"; 04:59: "Yes the spend the
 packet", of a packet testing whether the exchange, taken as a motion of the world, gives the sign (Sib 593).
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. A copy is a place in space, three
 whole numbers, with a frame, a way's number. A turn of the whole world turns every place and every frame by the
 same turn. The frame turns are read by hand as the lifts of turns of space (Sib 575, P8): headTurn (b45caa3) about
 the second axis, otherHalfTurn (f224856) about the third, halfTurnX here about the first. The third turn about the
 diagonal is written with whole numbers as twice a turn: its frame map is the sum of the identity and the three half
 turns, and it doubles a frame's length.
statement: in words.
 1. Pos3: a place in space, three whole numbers.
 2. halfTurnX q: the half turn (u, v) to (-i v, -i u), about the first axis.
 3. thirdTurn q: q plus its three half turns; twice the turn by a third about the diagonal, carrying the first axis
    to the second, the second to the third and the third to the first.
 4. rotX, rotY, rotZ, rotThird: the same turns on places: half turns about the three axes, and the third turn
    (x, y, z) to (z, x, y).
 5. negP p: the place opposite p through the middle.
 6. copyTurn P F c: a copy with its place moved by P and its frame by F. turnX, turnY, turnZ, turnThird: the four
    turns of a copy. A turn of the whole world applies the same one to both copies.
 7. bandAboutZ p f: two copies, at p and at the opposite place, with frames f and K f: a band with one half twist
    about the third axis. The band about the second axis is bc59a30's band p (negP p) f.
 8. singletAmp: the real part of u1 v2 - v1 u2, an amplitude of two copies that reads their frames: a witness.
 9. tripletAmp: the real part of u1 v2 + v1 u2: a witness for the open case.
 10. quarterTurn q: q plus its third half turn; twice, over the root of two, the quarter turn about the third axis,
    carrying the first axis to the second. rotQuarter: the same on places, (x, y, z) to (-y, x, z). The master tree
    has a quarter turn about a line along the third axis for places (APFOne.TubesInSpace); its lift to frames is
    this seat's, by hand.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnBackThePairTurnedWithOppositeSensesAndTheSecondHalfTurn

set_option autoImplicit false

namespace APFSib.WorldTurned

open APFPaper6.TurnRule3 APFSib.Exclusion APFSib.TheBand APFSib.BreakingTheBand

/-- 1. A place in space. -/
abbrev Pos3 : Type := ℤ × ℤ × ℤ

/-- 2. The half turn about the first axis, (u, v) to (-i v, -i u). -/
def halfTurnX (q : Num4) : Num4 := ⟨q.z, -q.y, q.x, -q.r⟩

/-- 3. Twice the third turn about the diagonal: q plus its three half turns. -/
def thirdTurn (q : Num4) : Num4 :=
  ⟨q.r + q.x - q.y + q.z, -q.r + q.x - q.y - q.z, q.r + q.x + q.y - q.z, -q.r + q.x + q.y + q.z⟩

/-- 4. The same turns on places. -/
def rotX (p : Pos3) : Pos3 := (p.1, -p.2.1, -p.2.2)
def rotY (p : Pos3) : Pos3 := (-p.1, p.2.1, -p.2.2)
def rotZ (p : Pos3) : Pos3 := (-p.1, -p.2.1, p.2.2)
def rotThird (p : Pos3) : Pos3 := (p.2.2, p.1, p.2.1)

/-- 5. The opposite place. -/
def negP (p : Pos3) : Pos3 := (-p.1, -p.2.1, -p.2.2)

/-- 6. A copy turned, and the four turns. -/
def copyTurn (P : Pos3 → Pos3) (F : Num4 → Num4) (c : Pos3 × Num4) : Pos3 × Num4 := (P c.1, F c.2)
def turnX : Pos3 × Num4 → Pos3 × Num4 := copyTurn rotX halfTurnX
def turnY : Pos3 × Num4 → Pos3 × Num4 := copyTurn rotY headTurn
def turnZ : Pos3 × Num4 → Pos3 × Num4 := copyTurn rotZ otherHalfTurn
def turnThird : Pos3 × Num4 → Pos3 × Num4 := copyTurn rotThird thirdTurn

/-- 7. The band with one half twist about the third axis. -/
def bandAboutZ (p : Pos3) (f : Num4) : (Pos3 × Num4) × (Pos3 × Num4) := ((p, f), (negP p, otherHalfTurn f))

/-- 8. The real part of u1 v2 - v1 u2. -/
def singletAmp (c d : Pos3 × Num4) : ℤ := c.2.r * d.2.y - c.2.x * d.2.z - c.2.y * d.2.r + c.2.z * d.2.x

/-- 9. The real part of u1 v2 + v1 u2. -/
def tripletAmp (c d : Pos3 × Num4) : ℤ := c.2.r * d.2.y - c.2.x * d.2.z + c.2.y * d.2.r - c.2.z * d.2.x

/-- 10. The quarter turn about the third axis, on frames (written as q plus K q) and on places, and of a copy. -/
def quarterTurn (q : Num4) : Num4 := ⟨q.r + q.x, q.x - q.r, q.y - q.z, q.z + q.y⟩
def rotQuarter (p : Pos3) : Pos3 := (-p.2.1, p.1, p.2.2)
def turnQuarter : Pos3 × Num4 → Pos3 × Num4 := copyTurn rotQuarter quarterTurn

end APFSib.WorldTurned
