/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_GaussianMovesOfAWayTheThreeHalfTurnsTheHoldsAndTheFamilyOfEight
title: Gaussian moves of a way, the three half turns, the holds, and the family of eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 11:03: "yes", to testing whether one sentence of covariance, "a heading seen
 from another frame is the heading turn conjugated by the turn that takes one frame to the other", carries both P8
 (the corner) and P9 (three axes). Auditor 215 (18 December): the oriented pair UK = IU, UI = -KU forces the corner
 to a(1 + J); the heading J and its hold-conjugates generate the eight. Closet 83cce14 (three axes), whose
 definition files are copied here byte for byte.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. A move of a way: a map of its two Gaussian parts (u, v) to (a u + b v, c u + d v), kept as its eight whole
    numbers; moves compose by the product of their coefficients; act reads a move as a map of Num4 (83cce14's gmap).
 2. The moves named: the identity, the heading turn J, the half turns I and K, and the common knock.
 3. The negative of a move, and the turned-back move (conjugate transpose), which undoes a hold.
 4. The holds: the thirty-two moves that put one unit in each row and each column.
 5. The family of eight: plus and minus the identity, I, J and K.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_MapsOfAWaysTwoGaussianPartsTheCommonKnockTheQuarterTurnAboutAnAxisAndTheMirror

set_option autoImplicit false

namespace APFSib.Covariance

open APFPaper6.TurnRule3 APFSib.ThreeAxes

/-- 1. A move of a way, by its eight whole numbers: (u, v) to (a u + b v, c u + d v), a = a1 + a2 i and so on. -/
structure Move where
  a1 : ℤ
  a2 : ℤ
  b1 : ℤ
  b2 : ℤ
  c1 : ℤ
  c2 : ℤ
  d1 : ℤ
  d2 : ℤ
deriving DecidableEq

/-- 1. The move read as a map of the way's number. -/
def act (M : Move) : Num4 → Num4 := gmap M.a1 M.a2 M.b1 M.b2 M.c1 M.c2 M.d1 M.d2

/-- 1. One move after another: the product of their coefficients (M after N). -/
def comp (M N : Move) : Move :=
  ⟨M.a1 * N.a1 - M.a2 * N.a2 + (M.b1 * N.c1 - M.b2 * N.c2), M.a1 * N.a2 + M.a2 * N.a1 + (M.b1 * N.c2 + M.b2 * N.c1),
    M.a1 * N.b1 - M.a2 * N.b2 + (M.b1 * N.d1 - M.b2 * N.d2), M.a1 * N.b2 + M.a2 * N.b1 + (M.b1 * N.d2 + M.b2 * N.d1),
    M.c1 * N.a1 - M.c2 * N.a2 + (M.d1 * N.c1 - M.d2 * N.c2), M.c1 * N.a2 + M.c2 * N.a1 + (M.d1 * N.c2 + M.d2 * N.c1),
    M.c1 * N.b1 - M.c2 * N.b2 + (M.d1 * N.d1 - M.d2 * N.d2), M.c1 * N.b2 + M.c2 * N.b1 + (M.d1 * N.d2 + M.d2 * N.d1)⟩

/-- 2. The identity. -/
def one : Move := ⟨1, 0, 0, 0, 0, 0, 1, 0⟩

/-- 2. The heading turn J: (u, v) to (-v, u). -/
def J : Move := ⟨0, 0, -1, 0, 1, 0, 0, 0⟩

/-- 2. The half turn I: (u, v) to (-i v, -i u). -/
def I : Move := ⟨0, 0, 0, -1, 0, -1, 0, 0⟩

/-- 2. The half turn K: (u, v) to (-i u, i v). -/
def K : Move := ⟨0, -1, 0, 0, 0, 0, 0, 1⟩

/-- 2. The common knock: (u, v) to (i u, i v). -/
def knock : Move := ⟨0, 1, 0, 0, 0, 0, 0, 1⟩

/-- 3. The negative of a move. -/
def neg (M : Move) : Move := ⟨-M.a1, -M.a2, -M.b1, -M.b2, -M.c1, -M.c2, -M.d1, -M.d2⟩

/-- 3. The turned-back move: the conjugate transpose. -/
def back (M : Move) : Move := ⟨M.a1, -M.a2, M.c1, -M.c2, M.b1, -M.b2, M.d1, -M.d2⟩

/-- 4. The four Gaussian units, as pairs of whole numbers. -/
def units : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- 4. The holds: one unit in each row and each column, on the diagonal or off it. -/
def holds : List Move :=
  (units.flatMap fun u => units.map fun w => (⟨u.1, u.2, 0, 0, 0, 0, w.1, w.2⟩ : Move)) ++
    (units.flatMap fun u => units.map fun w => (⟨0, 0, u.1, u.2, w.1, w.2, 0, 0⟩ : Move))

/-- 5. The family of eight. -/
def eight : List Move := [one, neg one, I, neg I, J, neg J, K, neg K]

end APFSib.Covariance
