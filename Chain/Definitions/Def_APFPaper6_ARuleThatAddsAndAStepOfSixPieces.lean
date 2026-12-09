/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_ARuleThatAddsAndAStepOfSixPieces
title: What it is for a map of numbers, and for a rule on numbers at every place, to add, take multiples through and go with the quarter turn; a pattern with a number at one place; the piece read off a map; and a step of six pieces, one for each neighbour
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's "yes" of 2026-11-21 10:59 HST to this seat's question "Shall I take the owed direction
 next: that a rule which adds, is the same at every place and reaches only neighbours has to be a step of
 pieces?" (a direction; no ruling). His ruling of 2026-11-20 13:28 HST that a way's carrying goes with
 the quarter turn (this seat's record
 RULING_after_a_gain_the_other_side_cannot_be_gained_and_a_ways_carrying_goes_with_the_quarter_turn_2026-11-20).
 His ruling of 2026-11-19 13:31 HST that a way holds one two-part number and nothing more.
 Def_APFPaper6_TheSameAtEveryPlaceAndOnlyNeighbours (pass 166); Def_APFPaper6_TheRankOfAPiece (pass 163);
 Def_APFPaper6_APieceAndAStepOnTheEightCorners (pass 161).
standing: SUPPLIED. Bare data. It meets no declared form. THIS SEAT'S READING, NOT RULED: for a number with
 four parts, read as one two-part number, the quarter turn of the ruling of 2026-11-20 13:28 HST is
 taken to be the product with the unit of the first part on the far side. That ruling was given where a
 number was a pair of whole numbers.
statement: quarterTurnK q is q times the unit of the first part, on the far side. AddsOnNumbers f: f of a
 sum is the sum, f of a multiple is the multiple, and f of the quarter turn is the quarter turn.
 AddsOnPatterns R: the same three for a rule on a number at every place. onlyAt n q is the pattern with
 q at the place n and nothing elsewhere. pieceOf f is the piece made from what f gives the one and the
 unit of the second axis. pieceTimes t P is the piece P with both sides times t. piecesOf R a s is the
 piece read off what R gives at the place (0, 0, 0) for a number at one neighbour: the neighbour one
 hop back along the axis a when s is true, one hop on when s is false. sixPieces P is the rule that
 gives a place the six neighbours' numbers, each acted on by its piece, added.
-/
import Definitions.Def_APFPaper6_TheSameAtEveryPlaceAndOnlyNeighbours
import Definitions.Def_APFPaper6_TheRankOfAPiece
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- The quarter turn of a number: times the unit of the first part, on the far side. -/
def quarterTurnK (q : NumK K) : NumK K := qmulK q ⟨0, 1, 0, 0⟩

/-- A map of numbers that adds, takes multiples through and goes with the quarter turn. -/
def AddsOnNumbers (f : NumK K → NumK K) : Prop :=
  (∀ p q : NumK K, f (plusK p q) = plusK (f p) (f q))
    ∧ (∀ (t : K) (q : NumK K), f (scaleK t q) = scaleK t (f q))
    ∧ (∀ q : NumK K, f (quarterTurnK q) = quarterTurnK (f q))

/-- A rule on a number at every place that adds, takes multiples through and goes with the quarter turn. -/
def AddsOnPatterns (R : (V3 → NumK K) → V3 → NumK K) : Prop :=
  (∀ (Q Q' : V3 → NumK K) (x : V3), R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    ∧ (∀ (t : K) (Q : V3 → NumK K) (x : V3), R (fun y => scaleK t (Q y)) x = scaleK t (R Q x))
    ∧ (∀ (Q : V3 → NumK K) (x : V3), R (fun y => quarterTurnK (Q y)) x = quarterTurnK (R Q x))

/-- The pattern with `q` at the place `n` and nothing elsewhere. -/
def onlyAt (n : V3) (q : NumK K) (y : V3) : NumK K :=
  if y.x = n.x ∧ y.y = n.y ∧ y.z = n.z then q else ⟨0, 0, 0, 0⟩

/-- The piece made from what a map gives the one and the unit of the second axis. -/
def pieceOf (f : NumK K → NumK K) : PieceK K :=
  ⟨minusK (f ⟨1, 0, 0, 0⟩) (qmulK (f ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩),
    negK (qmulK (plusK (f ⟨1, 0, 0, 0⟩) (qmulK (f ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩)) ⟨0, 1, 0, 0⟩)⟩

/-- A piece with both sides times `t`. -/
def pieceTimes (t : K) (P : PieceK K) : PieceK K := ⟨scaleK t P.near, scaleK t P.far⟩

/-- The piece read off a rule for the neighbour one hop back (`true`) or on (`false`) along an axis. -/
def piecesOf (R : (V3 → NumK K) → V3 → NumK K) (a : ℕ) (s : Bool) : PieceK K :=
  pieceOf fun q => R (onlyAt (match s with
    | true => hopBack a ⟨0, 0, 0⟩
    | false => hopOn a ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩

/-- A step of six pieces: each neighbour's number acted on by its piece, the six added. -/
def sixPieces (P : ℕ → Bool → PieceK K) (Q : V3 → NumK K) (x : V3) : NumK K :=
  plusK
    (plusK
      (plusK (pact (P 0 true) (Q (hopBack 0 x))) (pact (P 0 false) (Q (hopOn 0 x))))
      (plusK (pact (P 1 true) (Q (hopBack 1 x))) (pact (P 1 false) (Q (hopOn 1 x)))))
    (plusK (pact (P 2 true) (Q (hopBack 2 x))) (pact (P 2 false) (Q (hopOn 2 x))))

end APFPaper6.TurnRuleK
