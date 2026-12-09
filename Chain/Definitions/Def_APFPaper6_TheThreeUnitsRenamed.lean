/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_TheThreeUnitsRenamed
title: Three turns that are square to one another with the third the product of the first two; a number, and a piece, with its three units renamed to three given numbers; and the renaming back
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go..." (a direction; no ruling). Def_APFPaper6_TheCharterOfTheStep (pass 162);
 Def_APFPaper6_AWaysNumberWithPartsInAnyRing (pass 159).
standing: SUPPLIED. Bare data. It meets no declared form.
statement: ThreeSquareTurns a b c: each of a, b, c times itself is minus one; a times b is c and b times a
 is minus c; b times c is a and c times b is minus a; c times a is b and a times c is minus b. renamed a
 b c q is the number q with its first unit read as a, its second as b and its third as c. renamedBack
 a b c q reads a number back along a, b and c. renamedPiece a b c P is the piece P with both sides
 renamed.
-/
import Definitions.Def_APFPaper6_TheCharterOfTheStep
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

/-- Three turns, square to one another, the third the product of the first two. -/
def ThreeSquareTurns (a b c : NumK K) : Prop :=
  qmulK a a = ⟨-1, 0, 0, 0⟩ ∧ qmulK b b = ⟨-1, 0, 0, 0⟩ ∧ qmulK c c = ⟨-1, 0, 0, 0⟩
    ∧ qmulK a b = c ∧ qmulK b a = negK c ∧ qmulK b c = a ∧ qmulK c b = negK a
    ∧ qmulK c a = b ∧ qmulK a c = negK b

/-- A number with its three units renamed to `a`, `b`, `c`. -/
def renamed (a b c q : NumK K) : NumK K :=
  ⟨q.r + q.x * a.r + q.y * b.r + q.z * c.r,
    q.x * a.x + q.y * b.x + q.z * c.x,
    q.x * a.y + q.y * b.y + q.z * c.y,
    q.x * a.z + q.y * b.z + q.z * c.z⟩

/-- A number read back along `a`, `b`, `c`. -/
def renamedBack (a b c q : NumK K) : NumK K :=
  ⟨q.r, q.x * a.x + q.y * a.y + q.z * a.z, q.x * b.x + q.y * b.y + q.z * b.z,
    q.x * c.x + q.y * c.y + q.z * c.z⟩

/-- A piece with the three units renamed on both sides. -/
def renamedPiece (a b c : NumK K) (P : PieceK K) : PieceK K :=
  ⟨renamed a b c P.near, renamed a b c P.far⟩

end APFPaper6.TurnRuleK
