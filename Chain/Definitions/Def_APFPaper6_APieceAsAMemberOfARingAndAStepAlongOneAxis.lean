/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_APieceAsAMemberOfARingAndAStepAlongOneAxis
title: The difference and the negative of pieces; pieces as the members of a ring; a step of two pieces along one axis; and the published condition for such a step to be undone
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go...", to this seat's question "Shall I take one axis next, and test whether "can be undone" fixes
 the two pieces of a one-axis record as ours, up to a turn in place?" (a direction; no ruling).
 Def_APFPaper6_APieceAndAStepOnTheEightCorners (pass 161); Def_APFPaper6_ARuleThatAddsAndAStepOfSixPieces
 (pass 167). The published work read in passes 154 and 155 (arXiv 1306.1934v2), its eq. 17.
standing: SUPPLIED. Bare data. It meets no declared form. UndoneAlongOneAxis is the published eq. 17
 written for two pieces along one line, with n in place of one: this seat's writing of it, matched with
 the page by reading.
statement: pminus and pneg are the difference and the negative of pieces, side by side. A piece is made a
 member of a ring: the sum is padd, the product pmul, nothing is pzero and one is pscal 1. oneAxisStep
 a P M gives a place the number one hop back along the axis a acted on by P, plus the number one hop
 on acted on by M. UndoneAlongOneAxis P M n: P times its reverse plus M times its reverse is the plain
 number n; the same with the reverses first; and P times the reverse of M, M times the reverse of P,
 the reverse of P times M and the reverse of M times P are nothing.
-/
import Definitions.Def_APFPaper6_ARuleThatAddsAndAStepOfSixPieces
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- The difference of two pieces, side by side. -/
def pminus (A B : PieceK K) : PieceK K := ⟨minusK A.near B.near, minusK A.far B.far⟩

/-- The negative of a piece. -/
def pneg (A : PieceK K) : PieceK K := ⟨negK A.near, negK A.far⟩

instance : Zero (PieceK K) := ⟨pzero⟩

instance : One (PieceK K) := ⟨pscal 1⟩

instance : Add (PieceK K) := ⟨padd⟩

instance : Mul (PieceK K) := ⟨pmul⟩

instance : Neg (PieceK K) := ⟨pneg⟩

instance : Sub (PieceK K) := ⟨pminus⟩

/-- Pieces as the members of a ring. -/
instance : Ring (PieceK K) where
  add := (· + ·)
  add_assoc := by
    intro a b c
    show padd (padd a b) c = padd a (padd b c)
    ext <;> simp only [padd, plusK] <;> ring
  zero := 0
  zero_add := by
    intro a
    show padd pzero a = a
    ext <;> simp only [padd, pzero, plusK] <;> ring
  add_zero := by
    intro a
    show padd a pzero = a
    ext <;> simp only [padd, pzero, plusK] <;> ring
  add_comm := by
    intro a b
    show padd a b = padd b a
    ext <;> simp only [padd, plusK] <;> ring
  mul := (· * ·)
  left_distrib := by
    intro a b c
    show pmul a (padd b c) = padd (pmul a b) (pmul a c)
    ext <;> simp only [padd, pmul, plusK, minusK, qmulK] <;> ring
  right_distrib := by
    intro a b c
    show pmul (padd a b) c = padd (pmul a c) (pmul b c)
    ext <;> simp only [padd, pmul, plusK, minusK, qmulK] <;> ring
  zero_mul := by
    intro a
    show pmul pzero a = pzero
    ext <;> simp only [pmul, pzero, plusK, minusK, qmulK] <;> ring
  mul_zero := by
    intro a
    show pmul a pzero = pzero
    ext <;> simp only [pmul, pzero, plusK, minusK, qmulK] <;> ring
  mul_assoc := by
    intro a b c
    show pmul (pmul a b) c = pmul a (pmul b c)
    ext <;> simp only [pmul, plusK, minusK, qmulK] <;> ring
  one := 1
  one_mul := by
    intro a
    show pmul (pscal 1) a = a
    ext <;> simp only [pmul, pscal, plusK, minusK, qmulK] <;> ring
  mul_one := by
    intro a
    show pmul a (pscal 1) = a
    ext <;> simp only [pmul, pscal, plusK, minusK, qmulK] <;> ring
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg := by
    intro a b
    show pminus a b = padd a (pneg b)
    ext <;> simp only [pminus, padd, pneg, plusK, minusK, negK] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by
    intro a
    show padd (pneg a) a = pzero
    ext <;> simp only [padd, pneg, pzero, plusK, negK] <;> ring

/-- A step of two pieces along one axis. -/
def oneAxisStep (a : ℕ) (P M : PieceK K) (Q : V3 → NumK K) (x : V3) : NumK K :=
  plusK (pact P (Q (hopBack a x))) (pact M (Q (hopOn a x)))

/-- The published eq. 17 for two pieces along one line, with `n` for one. -/
def UndoneAlongOneAxis (P M : PieceK K) (n : K) : Prop :=
  padd (pmul P (padj P)) (pmul M (padj M)) = pscal n
    ∧ padd (pmul (padj P) P) (pmul (padj M) M) = pscal n
    ∧ pmul P (padj M) = pzero ∧ pmul M (padj P) = pzero
    ∧ pmul (padj P) M = pzero ∧ pmul (padj M) P = pzero

end APFPaper6.TurnRuleK
