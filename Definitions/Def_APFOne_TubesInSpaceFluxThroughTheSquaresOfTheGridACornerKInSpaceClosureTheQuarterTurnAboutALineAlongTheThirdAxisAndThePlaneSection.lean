/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TubesInSpaceFluxThroughTheSquaresOfTheGridACornerKInSpaceClosureTheQuarterTurnAboutALineAlongTheThirdAxisAndThePlaneSection
title: Tubes in space: flux through the squares of the grid, a place a corner of a square, K in space, closure, the
 quarter turn about a line along the third axis acting on squares, and the plane section at a height
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:51 Pacific: "see sibs latest and proceed", after this
 seat's line of 12:46 that it would type NOTE 460, section 3 next. Record 135. NOTE 460, section 3. Closure is Sib's
 flux closure (row 490) said of counts on squares.
status: SUPPLIED definitions: plain arithmetic of the grid's places and squares. K, closure and the turn's keeping the
 loop squares are the hypotheses of the theorem file beside this one, not facts assumed of the world.
statement: definitions only, and no claim.
 1. corner3 v n c: the place v is a corner of the square with normal axis n and lower corner c.
 2. K3 f: every place is a corner of exactly one square whose flux is not nought.
 3. up n c: one step along axis n. closure f: the flux out of every unit cube is nought.
 4. turnN, turnC a b: the quarter turn about the line along the third axis through the centre of the square with
    lower corner (a, b), on a square's normal and lower corner. turnKeeps a b f: it takes loop squares to loop
    squares.
 5. section f z: the squares with normal along the third axis at height z that carry a loop, as squares of the plane.
note: Beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFOne.TubesInSpace

/-- 1. The place `v` is a corner of the square with normal axis `n` and lower corner `c`. -/
def corner3 (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ × ℤ × ℤ → Prop
  | 0, c => v.1 = c.1 ∧ (v.2.1 - c.2.1 = 0 ∨ v.2.1 - c.2.1 = 1) ∧ (v.2.2 - c.2.2 = 0 ∨ v.2.2 - c.2.2 = 1)
  | 1, c => v.2.1 = c.2.1 ∧ (v.1 - c.1 = 0 ∨ v.1 - c.1 = 1) ∧ (v.2.2 - c.2.2 = 0 ∨ v.2.2 - c.2.2 = 1)
  | 2, c => v.2.2 = c.2.2 ∧ (v.1 - c.1 = 0 ∨ v.1 - c.1 = 1) ∧ (v.2.1 - c.2.1 = 0 ∨ v.2.1 - c.2.1 = 1)

/-- 2. K in space. -/
def K3 (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) : Prop :=
  ∀ v : ℤ × ℤ × ℤ, ∃! nc : Fin 3 × (ℤ × ℤ × ℤ), f nc.1 nc.2 ≠ 0 ∧ corner3 v nc.1 nc.2

/-- 3. One step along an axis, and closure. -/
def up : Fin 3 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, c => (c.1 + 1, c.2.1, c.2.2)
  | 1, c => (c.1, c.2.1 + 1, c.2.2)
  | 2, c => (c.1, c.2.1, c.2.2 + 1)

def closure (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) : Prop :=
  ∀ c, (f 0 (up 0 c) - f 0 c) + (f 1 (up 1 c) - f 1 c) + (f 2 (up 2 c) - f 2 c) = 0

/-- 4. The quarter turn about the line along the third axis through the centre of the square at `(a, b)`. -/
def turnN : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

def turnC (a b : ℤ) : Fin 3 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, c => (a + b - c.2.1, b - a + c.1, c.2.2)
  | 1, c => (a + b + 1 - c.2.1, b - a + c.1, c.2.2)
  | 2, c => (a + b - c.2.1, b - a + c.1, c.2.2)

def turnKeeps (a b : ℤ) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) : Prop :=
  ∀ n c, f n c ≠ 0 → f (turnN n) (turnC a b n c) ≠ 0

/-- 5. The plane section at height `z`. -/
def section3 (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (z : ℤ) : Set (ℤ × ℤ) := {s | f 2 (s.1, s.2, z) ≠ 0}

end APFOne.TubesInSpace
