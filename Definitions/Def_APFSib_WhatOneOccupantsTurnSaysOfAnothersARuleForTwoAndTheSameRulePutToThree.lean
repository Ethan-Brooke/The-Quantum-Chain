/-
name: APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree
title: What one occupant's turn says of another's, a rule for two, and the same rule put to three
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. tells: 1 if alike, -1 if opposite. i: the quarter turn. Alike, Opposite, Stand: how two stand under a rule.
 2. three: what three hold, by the same rule twice. TurnsTheJoint: a turn of either is one of the two quarter turns.
 3. mir, times, forthBack, bothBack: the mirror, the product, and the product with one or both read the other way.
 4. onHeading, againstHeading: the two parts of a number on file.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace APFSib.Liar

section Ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- What one occupant's turn says of another's: `1` if alike, `-1` if opposite. -/
def tells (A B : Module.End ℝ V) : Module.End ℝ V := -(A * B)

end Ring

/-- The quarter turn. -/
def i : GaussianInt := ⟨0, 1⟩

/-- Two are alike in `f` when a turn of either is the same turn of what they hold; opposite when it is the reverse. -/
def Alike (f : GaussianInt → GaussianInt → GaussianInt) : Prop := ∀ z w, f (i * z) w = f z (i * w)

def Opposite (f : GaussianInt → GaussianInt → GaussianInt) : Prop := ∀ z w, f (i * z) w = -f z (i * w)

/-- The rule for any two: always alike (`true`), or always opposite (`false`). -/
def Stand (r : Bool) (f : GaussianInt → GaussianInt → GaussianInt) : Prop := if r then Alike f else Opposite f

section OneRule

variable (B : GaussianInt →+ GaussianInt →+ GaussianInt)

/-- What three hold: what the first two hold, held with the third, by the same rule. -/
def three (z w u : GaussianInt) : GaussianInt := B (B z w) u

/-- A turn of either of two is a turn of what they hold: one of the two quarter turns, `i` or `-i`. -/
def TurnsTheJoint : Prop :=
  ((∀ z w, B (i * z) w = i * B z w) ∨ ∀ z w, B (i * z) w = -(i * B z w)) ∧
    ((∀ z w, B z (i * w) = i * B z w) ∨ ∀ z w, B z (i * w) = -(i * B z w))

end OneRule

/-- The mirror, as an additive map, and the rule that multiplies after mirroring as asked. -/
def mir : GaussianInt →+ GaussianInt := AddMonoidHom.mk' star (fun a b => star_add a b)

def times : GaussianInt →+ GaussianInt →+ GaussianInt := AddMonoidHom.mul

/-- First forward, second backward. -/
def forthBack : GaussianInt →+ GaussianInt →+ GaussianInt := times.compr₂ (AddMonoidHom.id _) |>.compl₂ mir

/-- Both backward. -/
def bothBack : GaussianInt →+ GaussianInt →+ GaussianInt := (times.comp mir).compl₂ mir

open APFPaper6.TurnRule3 APFPaper6.TwoWays in
/-- A way's number on the heading with the axis, and against it. -/
def onHeading (a : Num4) : GaussianInt := ⟨a.r, a.x⟩

open APFPaper6.TurnRule3 APFPaper6.TwoWays in
def againstHeading (a : Num4) : GaussianInt := ⟨a.y, a.z⟩

end APFSib.Liar
