/-
name: APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane
title: One raw block of two members, the two knocks, the two readings, and a joint onto one plane
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Raw, Plane, raw: four whole numbers; two; the raw pair. knock1, knock2: each member's quarter turn.
 2. prodR, conjR: the product and the conjugate reading. turn: the plane's own quarter turn.
 3. Lin and its app, neg, IsQuarter: a map of the plane by four entries. Joint: a reading that adds, is onto, and is moved
    by each knock by a fixed map.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Builder.Orient572

/-- The raw joint of one block: four whole numbers. -/
abbrev Raw := ℤ × ℤ × ℤ × ℤ

/-- The joint's plane: one Gaussian number as two whole numbers. -/
abbrev Plane := ℤ × ℤ

/-- The raw pair of `a = p + i q` and `b = r + i s`. -/
def raw (p q r s : ℤ) : Raw := (p * r, p * s, q * r, q * s)

/-- The first member's knock, `a ↦ i a`, on the raw joint. -/
def knock1 (x : Raw) : Raw := (-x.2.2.1, -x.2.2.2, x.1, x.2.1)

/-- The second member's knock, `b ↦ i b`, on the raw joint. -/
def knock2 (x : Raw) : Raw := (-x.2.1, x.1, -x.2.2.2, x.2.2.1)

/-- The product reading: `a b`. -/
def prodR (x : Raw) : Plane := (x.1 - x.2.2.2, x.2.1 + x.2.2.1)

/-- The conjugate reading: `a conj(b)`. -/
def conjR (x : Raw) : Plane := (x.1 + x.2.2.2, x.2.2.1 - x.2.1)

/-- The plane's own quarter turn, multiplication by `i`. -/
def turn (v : Plane) : Plane := (-v.2, v.1)

/-- A linear map of the plane, by its four entries `[[a, b], [c, d]]`. -/
@[ext] structure Lin where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Lin

def app (T : Lin) (v : Plane) : Plane := (T.a * v.1 + T.b * v.2, T.c * v.1 + T.d * v.2)

def neg (T : Lin) : Lin := ⟨-T.a, -T.b, -T.c, -T.d⟩

/-- A quarter turn of the plane: done twice, it reverses every point. -/
def IsQuarter (T : Lin) : Prop := ∀ v, T.app (T.app v) = -v

end Lin

open Lin

/-- The setting: a joint `F` reads the raw joint onto one plane, additively and onto, and each
member's knock acts on the joint by a fixed linear map of the plane (`T` for the first, `V` for
the second). -/
structure Joint where
  F : Raw →+ Plane
  onto : Function.Surjective F
  T : Lin
  V : Lin
  first : ∀ x, F (knock1 x) = T.app (F x)
  second : ∀ x, F (knock2 x) = V.app (F x)

namespace Joint

variable (J : Joint)

end Joint

/-- The plane's own quarter turn as a linear map. -/
def turnLin : Lin := ⟨0, -1, 1, 0⟩

end Builder.Orient572
