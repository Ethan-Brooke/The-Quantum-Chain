/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 322, 2026-12-01; not gated, not reviewed)
name: APFOne_TheKindOfMapsTheUndoCanHoldFlatStraightOrCrossedWithFourthRootRatiosTimesAScalarNotNoughtTheReadingsAxisAndRowsOfOneSize
title: The kind of maps the undo can hold: flat, straight or crossed with fourth-root ratios, times a scalar not
 nought; the x-reading's axis at each class place; and rows of one size
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 07:02 Pacific: "She's building it". Sib's MSG_330 (06:59), ask 2, the
 kinds row; her MSG_333 (07:26), section 3, items 1 to 3; her NOTE of 06:57, section 4, and her checks abort.py and
 abort2.py. Sib's coins at the class places (rClass, rows rClass_000 to rClass_211); pass 297's Gaussian table
 (qwGtab).
status: DEFINITIONS.
statement: in words.
 1. (unit4) The four fourth roots of one in the Gaussian whole numbers: 1, i, -1, -i.
 2. (flatG) The flat map with first column (1, b) and first row (1, a), for fourth roots a and b: its fourth entry is
    minus a times b, so its columns are orthogonal.
 3. (straightG, crossedG) The straight map (1, 0; 0, u) and the crossed map (0, 1; u, 0), for a fourth root u.
 4. (kindG) The twenty-four shapes: for k nought, the flat map of a and b; for k one, the straight map of b; for k
    two, the crossed map of b. (For k one and two the first root is not read.)
 5. (pivK) The entry that is one in each shape: the first entry, or for the crossed shapes the entry right of it.
 6. (IsKind) A complex map is of the kind when it is a scalar not nought times one of the twenty-four shapes, read
    as complex maps.
 7. (axTab) At each class place (context c, x and y each nought or one), the axis of the x-reading there: the star of
    the coin's first part times its second part, as read from Sib's rClass values.
 8. (rowsEven) Whether a Gaussian map's two entries through the row (1, v), and through (1, -v), have one norm each.
 9. (mul2) The product of two Gaussian maps, written entry by entry, for the tables.
 10. (isMul) Whether one Gaussian map is a given Gaussian number times another, entry by entry.
 11. (findU) The fourth root u with w equal to z times u, if there is one (else the last).
 12. (shapeOf) The shape a map would be a multiple of: crossed if its first entry is nought, straight if the entry
    right of it is, flat otherwise, with the roots read by findU.
 13. (OfShape) Whether a Gaussian map is its one-entry, not nought, times the shape shapeOf names.
note: The theorems that tie these to the world are in this pass's Thm file. The kind is Sib's of MSG_333, with the
 straight and crossed maps also taken with fourth-root ratios, so that the quarter word keeps it. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace APFOne.Kinds

/-- 1. The four fourth roots of one. -/
def unit4 : Fin 4 → GaussianInt := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]

/-- 2. The flat map with first row (1, a) and first column (1, b), a and b fourth roots of one. -/
def flatG (ia ib : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨1, 0⟩, unit4 ia; unit4 ib, -(unit4 ia * unit4 ib)]

/-- 3. The straight map (1, 0; 0, u) and the crossed map (0, 1; u, 0), u a fourth root of one. -/
def straightG (iu : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨1, 0⟩, 0; 0, unit4 iu]

def crossedG (iu : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, ⟨1, 0⟩; unit4 iu, 0]

/-- 4. The twenty-four shapes. -/
def kindG (k : Fin 3) (ia ib : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  if k = 0 then flatG ia ib else if k = 1 then straightG ib else crossedG ib

/-- 5. The entry of the first row that is one in each shape. -/
def pivK (k : Fin 3) : Fin 2 := if k = 2 then 1 else 0

/-- 6. A complex map of the kind: a scalar not nought times one of the shapes. -/
def IsKind (G : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ g : ℂ, g ≠ 0 ∧ ∃ (k : Fin 3) (ia ib : Fin 4), G = g • (kindG k ia ib).map GaussianInt.toComplex

/-- 7. The x-reading's axis at each class place. -/
def axTab (c : Fin 3) (x y : ℤ) : GaussianInt :=
  if c = 0 then (if x = 0 then ⟨0, -1⟩ else ⟨-1, 0⟩)
  else if c = 1 then ⟨0, -1⟩
  else (if y = 0 then ⟨0, -1⟩ else ⟨1, 0⟩)

/-- 8. Whether both rows (1, v) and (1, -v) through `G` have entries of one norm. -/
def rowsEven (v : GaussianInt) (G : Matrix (Fin 2) (Fin 2) GaussianInt) : Prop :=
  (G 0 0 + v * G 1 0).norm = (G 0 1 + v * G 1 1).norm ∧ (G 0 0 - v * G 1 0).norm = (G 0 1 - v * G 1 1).norm

instance (v : GaussianInt) (G : Matrix (Fin 2) (Fin 2) GaussianInt) : Decidable (rowsEven v G) := by
  unfold rowsEven; infer_instance


/-- 9. The product of two Gaussian maps, entry by entry. -/
def mul2 (A B : Matrix (Fin 2) (Fin 2) GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1;
     A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]

/-- 10. Whether `M` is `z` times `N`, entry by entry. -/
def isMul (M N : Matrix (Fin 2) (Fin 2) GaussianInt) (z : GaussianInt) : Prop :=
  M 0 0 = z * N 0 0 ∧ M 0 1 = z * N 0 1 ∧ M 1 0 = z * N 1 0 ∧ M 1 1 = z * N 1 1

instance (M N : Matrix (Fin 2) (Fin 2) GaussianInt) (z : GaussianInt) : Decidable (isMul M N z) := by
  unfold isMul; infer_instance

/-- 11. The fourth root u with `w = z * u`, if there is one (else the last). -/
def findU (z w : GaussianInt) : Fin 4 :=
  if w = z * unit4 0 then 0 else if w = z * unit4 1 then 1 else if w = z * unit4 2 then 2 else 3

/-- 12. The shape a map would be a multiple of: crossed if its first entry is nought, straight if the entry right of
it is, flat otherwise. -/
def shapeOf (M : Matrix (Fin 2) (Fin 2) GaussianInt) : Fin 3 × Fin 4 × Fin 4 :=
  if M 0 0 = 0 then (2, 0, findU (M 0 1) (M 1 0))
  else if M 0 1 = 0 then (1, 0, findU (M 0 0) (M 1 1))
  else (0, findU (M 0 0) (M 0 1), findU (M 0 0) (M 1 0))

/-- 13. Whether a Gaussian map is its one-entry, not nought, times the shape `shapeOf` names. -/
def OfShape (M : Matrix (Fin 2) (Fin 2) GaussianInt) : Prop :=
  M 0 (pivK (shapeOf M).1) ≠ 0 ∧
    isMul M (kindG (shapeOf M).1 (shapeOf M).2.1 (shapeOf M).2.2) (M 0 (pivK (shapeOf M).1))

instance (M : Matrix (Fin 2) (Fin 2) GaussianInt) : Decidable (OfShape M) := by
  unfold OfShape; infer_instance

end APFOne.Kinds
