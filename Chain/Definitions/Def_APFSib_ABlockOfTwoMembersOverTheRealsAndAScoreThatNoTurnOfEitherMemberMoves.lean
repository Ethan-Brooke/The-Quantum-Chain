/-
name: APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves
title: A block of two members over the reals, and a score that no turn of either member moves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Block, raw, plus, turn1, turn2: a raw pair, sums, and each member's quarter turn.
 2. prodSize, conjSize: the squared sizes of the product and of the mirrored product. Score, Score.of: any square form.
 3. Blind: neither member's turn moves the score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.BlindJoint

@[ext] structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- The raw pair of p + iq and r + is. -/
def raw (p q r s : ℝ) : Block := ⟨p * r, p * s, q * r, q * s⟩

def plus (x y : Block) : Block := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- A quarter turn of the first member, and of the second. -/
def turn1 (x : Block) : Block := ⟨-x.c, -x.d, x.a, x.b⟩

def turn2 (x : Block) : Block := ⟨-x.b, x.a, -x.d, x.c⟩

/-- The size squared of the product zw, and of the conjugate reading z·conj w. -/
def prodSize (x : Block) : ℝ := (x.a - x.d) ^ 2 + (x.b + x.c) ^ 2

def conjSize (x : Block) : ℝ := (x.a + x.d) ^ 2 + (x.c - x.b) ^ 2

/-- Any quadratic form on the block, by its ten coefficients. -/
structure Score where
  (aa bb cc dd ab ac ad bc bd cd : ℝ)

def Score.of (S : Score) (x : Block) : ℝ :=
  S.aa * x.a ^ 2 + S.bb * x.b ^ 2 + S.cc * x.c ^ 2 + S.dd * x.d ^ 2 + S.ab * (x.a * x.b) +
    S.ac * (x.a * x.c) + S.ad * (x.a * x.d) + S.bc * (x.b * x.c) + S.bd * (x.b * x.d) +
    S.cd * (x.c * x.d)

/-- Neither member's own quarter turn moves the score. -/
def Blind (S : Score) : Prop := (∀ x, S.of (turn1 x) = S.of x) ∧ ∀ x, S.of (turn2 x) = S.of x

end APFSib.BlindJoint
