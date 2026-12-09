/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_TheRankOfAPiece
title: The size of a number, the product of two numbers as directions, a number times a plain number, and what it is for a piece to have rank at most one
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:55 HST: "do both in the order you thinnk best", to this seat's question
 "Shall I define rank for a piece next and finish the rank-one lemma, or bring the ledger up to date
 first?". Def_APFPaper6_APieceAndAStepOnTheEightCorners (pass 161).
standing: SUPPLIED. Bare data. It meets no declared form.
statement: normK q is the sum of the squares of the four parts. dotK u v is the sum of the products of
 like parts. scaleK t q is each part times t. RankAtMostOne P: the size of the first number of the piece
 is the size of the second, and twice the product of the two as directions is nothing. Read as a table
 with two rows and two columns over i on the far side, that says the piece's determinant is nothing.
 That reading is by hand, this seat's.
-/
import Definitions.Def_APFPaper6_APieceAndAStepOnTheEightCorners
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

def normK (q : NumK K) : K := q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z

def dotK (u v : NumK K) : K := u.r * v.r + u.x * v.x + u.y * v.y + u.z * v.z

def scaleK (t : K) (q : NumK K) : NumK K := ⟨t * q.r, t * q.x, t * q.y, t * q.z⟩

/-- The piece's determinant is nothing. -/
def RankAtMostOne (P : PieceK K) : Prop :=
  normK P.near - normK P.far = 0 ∧ 2 * dotK P.near P.far = 0

end APFPaper6.TurnRuleK
