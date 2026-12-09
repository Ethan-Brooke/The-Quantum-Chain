/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheTilingUnderHASquareOfTheGridByItsLowerLeftCornerACornerTheGridsTurnsAndMovesOnPlacesAndSquaresKAndHAndTheTubeArray
title: The tiling under H, in the plane: a square of the grid named by its lower-left corner, a place a corner of a
 square, the grid's quarter turns with a move acting on places and on squares, K (each place a corner of exactly one
 loop square), H (every place alike), and the tube array (one square in every two-by-two cell, period two)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:28 Pacific: "proceed", after this seat's line of 12:24
 that it would type the tiling step under H next. Record 135 (12:14): (a) the interface-local target, (b) H, every
 place alike, (c) A2's price, one record for each square carrying a loop. NOTE 457, section 2; Sib's 246 and 247.
status: SUPPLIED definitions: plain arithmetic of the plane's places and squares. K is what A2's cheapest gives under
 record 135 (c) with the unit at every place (Sib's 246, section 3); H is record 135 (b). Neither is assumed here as
 a fact about the world: both are the hypotheses of the theorem file beside this one.
statement: definitions only, and no claim.
 1. corner v s: the place v is a corner of the square whose lower-left corner is s.
 2. rotBy k v: v turned by k quarter turns about the origin. offs k: the shift that keeps a turned square named by
    its lower-left corner. onPlace k t, onSquare k t: the turn followed by the move t, on places and on squares.
 3. K S: every place is a corner of exactly one square of S.
 4. keeps S k t: the turn and move take S onto itself. H S: for any two places, some turn and move keeps S and takes
    the first to the second. No reflection is among them.
 5. rotSq s s': the square s' turned a quarter turn about the centre of the square s.
 6. tubeArray s0: the squares whose corner coordinates match s0's modulo two.
note: Beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFOne.TilingUnderH

/-- 1. The place `v` is a corner of the square with lower-left corner `s`. -/
def corner (v s : ℤ × ℤ) : Prop :=
  (v.1 - s.1 = 0 ∨ v.1 - s.1 = 1) ∧ (v.2 - s.2 = 0 ∨ v.2 - s.2 = 1)

/-- 2. `k` quarter turns about the origin. -/
def rotBy : Fin 4 → ℤ × ℤ → ℤ × ℤ
  | 0, v => v
  | 1, v => (-v.2, v.1)
  | 2, v => (-v.1, -v.2)
  | 3, v => (v.2, -v.1)

/-- The shift that keeps a turned square named by its lower-left corner. -/
def offs : Fin 4 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (-1, 0)
  | 2 => (-1, -1)
  | 3 => (0, -1)

def onPlace (k : Fin 4) (t v : ℤ × ℤ) : ℤ × ℤ := ((rotBy k v).1 + t.1, (rotBy k v).2 + t.2)
def onSquare (k : Fin 4) (t s : ℤ × ℤ) : ℤ × ℤ :=
  ((rotBy k s).1 + (offs k).1 + t.1, (rotBy k s).2 + (offs k).2 + t.2)

/-- 3. K: every place is a corner of exactly one square of `S`. -/
def K (S : Set (ℤ × ℤ)) : Prop := ∀ v : ℤ × ℤ, ∃! s : ℤ × ℤ, s ∈ S ∧ corner v s

/-- 4. A turn and move that take `S` onto itself; and H, every place alike. -/
def keeps (S : Set (ℤ × ℤ)) (k : Fin 4) (t : ℤ × ℤ) : Prop := ∀ s, s ∈ S ↔ onSquare k t s ∈ S
def H (S : Set (ℤ × ℤ)) : Prop := ∀ p q : ℤ × ℤ, ∃ k t, keeps S k t ∧ onPlace k t p = q

/-- 5. The square `s'` turned a quarter turn about the centre of the square `s`. -/
def rotSq (s s' : ℤ × ℤ) : ℤ × ℤ := (s.1 + s.2 - s'.2, s.2 - s.1 + s'.1)

/-- 6. The tube array through `s0`: one square in every two-by-two cell. -/
def tubeArray (s0 : ℤ × ℤ) : Set (ℤ × ℤ) := {s | (s.1 - s0.1) % 2 = 0 ∧ (s.2 - s0.2) % 2 = 0}

end APFOne.TilingUnderH
