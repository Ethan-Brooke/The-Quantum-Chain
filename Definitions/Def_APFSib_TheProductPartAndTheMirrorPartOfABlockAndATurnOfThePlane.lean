/-
name: APFSib_TheProductPartAndTheMirrorPartOfABlockAndATurnOfThePlane
title: The product part and the mirror part of a block, and a turn of the plane
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. prodPart, mirrPart, neg, total: the two parts of a block, each doubled; the reverse; the squared size.
 2. J: a quarter turn of the plane.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Module
import Definitions.Def_APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves
import Theorems.Thm_APFSib_a_score_that_no_turn_of_either_member_moves_is_a_multiple_of_the_products_size_and_one_of_the_mirrors_and_on_sums_hides_which_turned_only_without_the_mirror

set_option autoImplicit false

namespace APFSib.OneResolution

open APFSib.BlindJoint

/-- The product part and the mirror part of a block (each doubled, to stay with sums). -/
def prodPart (x : Block) : Block := ⟨x.a - x.d, x.b + x.c, x.b + x.c, x.d - x.a⟩

def mirrPart (x : Block) : Block := ⟨x.a + x.d, x.b - x.c, x.c - x.b, x.a + x.d⟩

def neg (x : Block) : Block := ⟨-x.a, -x.b, -x.c, -x.d⟩

def total (x : Block) : ℝ := x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2

/-- The turn of the plane, and its reverse. -/
def J : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun x := (-x.2, x.1)
  map_add' x y := by
    ext <;> simp [add_comm]
  map_smul' t x := by ext <;> simp

end APFSib.OneResolution
