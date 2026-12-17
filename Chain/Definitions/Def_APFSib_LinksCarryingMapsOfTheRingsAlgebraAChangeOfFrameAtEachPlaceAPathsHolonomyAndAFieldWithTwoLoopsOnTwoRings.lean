/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_LinksCarryingMapsOfTheRingsAlgebraAChangeOfFrameAtEachPlaceAPathsHolonomyAndAFieldWithTwoLoopsOnTwoRings
title: Links carrying maps of the rings' algebra: a change of frame at each place, a path's holonomy, and a field
 with two loops on two rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these" (Sib's list of 11:36, item 3: gauge beyond
 L(1), M15). The rings' algebra is row 752's (an end of record): the ring knocks D k and the heading turns
 headTurn j k generate every complex map (HGen n = ⊤). The abelian links of the tree (rows 421 to 424) carry
 powers of i.
status: SUPPLIED definitions; no claim. Whether the world's links carry such maps is a question for the author.
statement: Links (a map for each ordered pair of places, from the rings' algebra on n rings). reframe (a change of
 frame g, an invertible map at each place, acting on a link from x to y as g x, the link, then g y undone). hol (a
 path's holonomy: the links along it, the first first). endOf (where a path ends). twoLoops (on three places and
 two rings: the link from 0 to 1 is the knock of ring 0 done twice, the link from 0 to 2 is the heading turn of
 rings 0 and 1, every other link is the identity). oneKnockLoops (the same, with the knock of ring 0 done
 once on the link from 0 to 1). knockBack (the knock of a ring undone: minus i at that ring).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFSib.GaugeBeyondU1

open APFOccupant.RingWords APFSib.HeadingTurn Matrix

/-- 1. Links: a map of the rings' algebra on `n` rings for each ordered pair of places. -/
abbrev Links (V : Type) (n : ℕ) : Type := V → V → Matrix (Fin n) (Fin n) ℂ

/-- 2. A change of frame: an invertible map at each place, acting on the link from `x` to `y` as `g x`, the link,
then `g y` undone. -/
def reframe {V : Type} {n : ℕ} (g : V → (Matrix (Fin n) (Fin n) ℂ)ˣ) (L : Links V n) : Links V n :=
  fun x y => (g x : Matrix (Fin n) (Fin n) ℂ) * L x y * ((g y)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)

/-- 3. A path's holonomy from place `a` through the places of `l` in turn: the links along it, the first first. -/
def hol {V : Type} {n : ℕ} (L : Links V n) : V → List V → Matrix (Fin n) (Fin n) ℂ
  | _, [] => 1
  | a, b :: l => L a b * hol L b l

/-- 4. Where a path from `a` through the places of `l` ends. -/
def endOf {V : Type} : V → List V → V
  | a, [] => a
  | _, b :: l => endOf b l

/-- 7. The knock of ring `k` undone: the diagonal with minus `i` at `k`. -/
noncomputable def knockBack {n : ℕ} (k : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (Function.update 1 k (-Complex.I))

/-- 6. The same three places and two rings, with the knock of ring 0 done once on the link from 0 to 1. -/
noncomputable def oneKnockLoops : Links (Fin 3) 2 := fun x y =>
  if x = 0 ∧ y = 1 then D 0 else if x = 0 ∧ y = 2 then headTurn 0 1 else 1

/-- 5. On three places and two rings: the link from 0 to 1 is the knock of ring 0 done twice, the link from 0 to 2
is the heading turn of rings 0 and 1, every other link the identity. -/
noncomputable def twoLoops : Links (Fin 3) 2 := fun x y =>
  if x = 0 ∧ y = 1 then D 0 ^ 2 else if x = 0 ∧ y = 2 then headTurn 0 1 else 1

end APFSib.GaugeBeyondU1
