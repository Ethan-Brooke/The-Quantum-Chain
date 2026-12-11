/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_TheRealMatrixOfAComplexNumberOnThePlaneOfAPartAndASecondLoopWordOfOneWayThatUndoesTheFirst
title: The real two-by-two matrix by which a complex number multiplies the plane of a part; the plane of the part with the axis of a way's number; the place (-1, -1, 1); a second loop word of one way, which takes the part against the axis at that place and undoes the first loop word up to size; that word repeated; and a way's number with both parts multiplied by -4 + 2i
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 13:27 Pacific: "yes", to this seat's proposal of 13:16 to tie the loop word in at
 the quarter turn (Paper 5's J = (25R + 7I)/24), clauses 16 and 17 on the world's word, and clauses 13 and 14.
 Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin (13:10).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. cmat w: the real matrix with rows (re w, -im w) and (im w, re w): multiplication by w on the plane of a part.
 2. planeOf q: the part with the axis of a way's number, as a point of the real plane.
 3. undoPlace: the place (-1, -1, 1).
 4. undoWord: a second loop word, not the first run back: the making at the origin with the axis, nine ticks,
    the making at undoPlace against the axis, three ticks, and the making at the origin with the axis.
 5. undoPow n: the undoing loop word n times over.
 6. minusFourPlusTwoI q: a way's number with each of its two parts multiplied by -4 + 2i.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.Mirror

namespace APFSib.Holonomy

/-- 1. Multiplication by `w` on the real plane of a part. -/
def cmat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![w.re, -w.im], ![w.im, w.re]]

/-- 2. The part with the axis, as a point of the real plane. -/
def planeOf (q : Num4) : Fin 2 → ℝ := ![(q.r : ℝ), (q.x : ℝ)]

/-- 3. The place the undoing loop turns at. -/
def undoPlace : V3 := ⟨-1, -1, 1⟩

/-- 4. The undoing loop word. -/
def undoWord : List OneStep :=
  [.make ⟨0, 0, 0⟩ true] ++ nineTicks ++ [.make undoPlace false] ++ threeTicks ++ [.make ⟨0, 0, 0⟩ true]

/-- 5. The undoing loop word `n` times over. -/
def undoPow (n : ℕ) : List OneStep := (List.replicate n undoWord).flatten

/-- 6. Both parts multiplied by `-4 + 2i`. -/
def minusFourPlusTwoI (q : Num4) : Num4 :=
  ⟨-4 * q.r - 2 * q.x, 2 * q.r - 4 * q.x, -4 * q.y - 2 * q.z, 2 * q.y - 4 * q.z⟩

end APFSib.Holonomy
