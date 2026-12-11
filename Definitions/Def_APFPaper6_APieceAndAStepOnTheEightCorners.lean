/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_APieceAndAStepOnTheEightCorners
title: A piece that acts on both sides of a way's number, one piece after another, the reverse of a piece, a step on the eight corners as eight pieces, our step, and three of the published conditions written for any such step
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:25 HST: "yes - lets get after this with full focus and intent", to this
 seat's question "Shall I define the piece as a pair of numbers next, and write their conditions for any
 step on the eight corners?". Def_APFPaper6_AWaysNumberWithPartsInAnyRing (pass 159). The published
 conditions: G. M. D'Ariano and P. Perinotti, arXiv 1306.1934v2, eqs. 17 and 19 and the text after
 eq. 33, read on the page (notes of passes 154, 155).
standing: SUPPLIED. Bare data. It meets no declared form. The conditions are this seat's writing of the
 published ones for pieces that act on a way's number; that they are the published conditions is by
 reading the page, not typed.
statement: PieceK K is a pair of numbers; pact says what it does to a number: the first times the number,
 plus the second times the number times i on the far side. pmul is one piece after another, padd the
 sum, pzero nothing, pscal n the plain number n. conjK reverses the last three parts of a number, negK
 all four. padj is the reverse of a piece (its adjoint for the weight). halfPiece a s is one plus the
 side map of the axis a (s true, a hop forward) or one minus it (s false). ourPiece is the piece of three
 records x, y, z for each choice of forward or back. Gap says how two corners differ along one axis;
 gapPairs lists the pairs of choices with that difference; sumOver adds pieces over a list. overlapOne
 and overlapOther are the sums of a piece times the reverse of a piece, in each order, over the pairs of
 corners that differ in a given way. CanBeUndone A n: those sums are n where the corners are the same
 and nothing otherwise (the published eq. 17, with n for one). AddsTo A n: the eight pieces add to n
 (eq. 19). KeptByHalfTurns A: three pieces that can be undone carry A to A with the two other axes
 turned over (isotropy for the group of half turns).
-/
import Definitions.Def_APFPaper6_AWaysNumberWithPartsInAnyRing
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

/-- A piece: it acts on a number from the near side, and from the near side with i on the far side. -/
@[ext] structure PieceK (K : Type*) where
  near : NumK K
  far : NumK K

variable {K : Type*} [CommRing K]

def conjK (q : NumK K) : NumK K := ⟨q.r, -q.x, -q.y, -q.z⟩

def negK (q : NumK K) : NumK K := ⟨-q.r, -q.x, -q.y, -q.z⟩

/-- What a piece does to a number. -/
def pact (P : PieceK K) (Q : NumK K) : NumK K :=
  plusK (qmulK P.near Q) (qmulK (qmulK P.far Q) ⟨0, 1, 0, 0⟩)

/-- One piece after another: `pmul P P'` does `P'` first. -/
def pmul (P P' : PieceK K) : PieceK K :=
  ⟨minusK (qmulK P.near P'.near) (qmulK P.far P'.far),
    plusK (qmulK P.near P'.far) (qmulK P.far P'.near)⟩

def padd (P P' : PieceK K) : PieceK K := ⟨plusK P.near P'.near, plusK P.far P'.far⟩

def pzero : PieceK K := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def pscal (n : K) : PieceK K := ⟨⟨n, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- The reverse of a piece. -/
def padj (P : PieceK K) : PieceK K := ⟨conjK P.near, negK (conjK P.far)⟩

/-- One plus the side map of an axis (a hop forward) or one minus it (a hop back). -/
def halfPiece (a : ℕ) (s : Bool) : PieceK K :=
  ⟨⟨1, 0, 0, 0⟩, match s with
    | true => negK (unitK a)
    | false => unitK a⟩

/-- Our step: the piece of three records x, y, z, for each choice of forward or back. -/
def ourPiece (s1 s2 s3 : Bool) : PieceK K :=
  pmul (halfPiece 2 s3) (pmul (halfPiece 1 s2) (halfPiece 0 s1))

/-- How two corners differ along one axis. -/
inductive Gap where
  | same
  | up
  | down

def gapPairs : Gap → List (Bool × Bool)
  | Gap.same => [(true, true), (false, false)]
  | Gap.up => [(true, false)]
  | Gap.down => [(false, true)]

def sumOver {α : Type} (l : List α) (f : α → PieceK K) : PieceK K :=
  l.foldr (fun a acc => padd (f a) acc) pzero

def overlapOne (A : Bool → Bool → Bool → PieceK K) (g1 g2 g3 : Gap) : PieceK K :=
  sumOver (gapPairs g1) fun a => sumOver (gapPairs g2) fun b => sumOver (gapPairs g3) fun c =>
    pmul (A a.1 b.1 c.1) (padj (A a.2 b.2 c.2))

def overlapOther (A : Bool → Bool → Bool → PieceK K) (g1 g2 g3 : Gap) : PieceK K :=
  sumOver (gapPairs g1) fun a => sumOver (gapPairs g2) fun b => sumOver (gapPairs g3) fun c =>
    pmul (padj (A a.1 b.1 c.1)) (A a.2 b.2 c.2)

/-- The published eq. 17, with `n` for one. -/
def CanBeUndone (A : Bool → Bool → Bool → PieceK K) (n : K) : Prop :=
  overlapOne A Gap.same Gap.same Gap.same = pscal n
    ∧ overlapOther A Gap.same Gap.same Gap.same = pscal n
    ∧ ∀ g1 g2 g3, ¬(g1 = Gap.same ∧ g2 = Gap.same ∧ g3 = Gap.same) →
        overlapOne A g1 g2 g3 = pzero ∧ overlapOther A g1 g2 g3 = pzero

/-- The published eq. 19, with `n` for one. -/
def AddsTo (A : Bool → Bool → Bool → PieceK K) (n : K) : Prop :=
  (sumOver [true, false] fun a => sumOver [true, false] fun b => sumOver [true, false] fun c =>
    A a b c) = pscal n

/-- Isotropy for the group of half turns. -/
def KeptByHalfTurns (A : Bool → Bool → Bool → PieceK K) : Prop :=
  ∃ ux vx uy vy uz vz : PieceK K,
    pmul ux vx = pscal 1 ∧ pmul uy vy = pscal 1 ∧ pmul uz vz = pscal 1
      ∧ (∀ s1 s2 s3, pmul ux (A s1 s2 s3) = pmul (A s1 (!s2) (!s3)) ux)
      ∧ (∀ s1 s2 s3, pmul uy (A s1 s2 s3) = pmul (A (!s1) s2 (!s3)) uy)
      ∧ (∀ s1 s2 s3, pmul uz (A s1 s2 s3) = pmul (A (!s1) (!s2) s3) uz)

end APFPaper6.TurnRuleK
