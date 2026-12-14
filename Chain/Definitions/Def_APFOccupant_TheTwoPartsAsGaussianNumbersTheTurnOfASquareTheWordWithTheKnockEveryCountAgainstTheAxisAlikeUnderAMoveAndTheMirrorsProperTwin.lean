/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheTwoPartsAsGaussianNumbersTheTurnOfASquareTheWordWithTheKnockEveryCountAgainstTheAxisAlikeUnderAMoveAndTheMirrorsProperTwin
title: A way's two parts read as Gaussian numbers; i to the n; the turn of a square; the word with the occupant's
 knock; every count against the axis alike under a move; and the mirror's proper twin, as a map of places and of
 fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 07:59 Pacific: "yes", to this seat's question of 07:53:
 should it type (a) that in the free world, moves keeping every count carry turned squares only to squares
 turned alike, so the tube form, and (b) that the checkerboard's proper twin needs a tick along the third axis
 reversed, which no tick carries. And, 07:59: "also consider a folded mobius strip". Also drawn on: pass 600
 (the general run shift; the word with the knock), pass 601 (the run's own maps; the proper twin, (x, y, z) to
 (y, x + 2, -z)), pass 603 (the knock and a link read as Gaussian numbers), Sib's side-exchange file, record
 135 (b) (no mirror flip), record 180 (the same knock at every place).
status: SUPPLIED. Typing choices of this seat, each named below.
statement: definitions.
 1. gw, ga: the part with the axis and the part against it, each read as one Gaussian number.
 2. E n: i to the n, n read modulo four.
 3. squareTurn L p: the links round the square whose lower corner is p, read in the order of the first two axes.
 4. knockLoopWord: pass 600's word: tick 0, the occupant's knock one place along the first axis, tick 1, tick 0,
    tick 1.
 5. againstCount: the count against the axis, the norm of ga.
 6. CountsAgainstAlikeUnderMove L a: every word moved by a, run from a moved place and read at a moved place,
    counts against the axis what it counts unmoved.
 7. twinPt, twinInv, twinField: the place map (x, y, z) to (y, x + 2, -z), its inverse, and a field carried by
    it with one map f on numbers at every place.
note: CountsAgainstAlikeUnderMove asks less than pass 600's CountsAlikeOneCellOver: one count of each reading,
 any move.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AStepAndAWordMovedAlongTheGridAndEveryCountOfEveryWordAlikeOneCellOver
import Definitions.Def_APFOccupant_ThePlacesTwoOutputsAsSignsAndAsOneGaussianNumberThePlainExchangeTheSignedExchangeAndTheTwoTwists

set_option autoImplicit false

namespace APFOccupant.OneHand

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying
open APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell APFOccupant.StripCircuit

/-- 1. The part with the axis, read as one Gaussian number. -/
def gw (v : Num4) : GaussianInt := toG (v.r, v.x)
/-- 1. The part against the axis, read as one Gaussian number. -/
def ga (v : Num4) : GaussianInt := toG (v.y, v.z)
/-- 2. i to the n, n read modulo four. -/
def E (n : ZMod 4) : GaussianInt := iU ^ n.val
/-- 3. The links round the square whose lower corner is p, in the order of the first two axes. -/
def squareTurn (L : Fin 3 → V3 → ZMod 4) (p : V3) : ZMod 4 :=
  L 0 p + L 1 (ahead 0 p) - L 0 (ahead 1 p) - L 1 p
/-- 4. Pass 600's word with the occupant's knock. -/
def knockLoopWord : List WorldStep := [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 1, .tick 0, .tick 1]
/-- 5. The count against the axis. -/
def againstCount (v : Num4) : ℤ := (ga v).norm
/-- 6. Every count against the axis alike under the move by a. -/
def CountsAgainstAlikeUnderMove (L : Fin 3 → V3 → ZMod 4) (a : V3) : Prop :=
  ∀ (l : List WorldStep) (p q : V3) (v : Num4),
    againstCount (runW L (moveWord a l) (onlyAt (shiftV p a) v) (shiftV q a)) =
      againstCount (runW L l (onlyAt p v) q)
/-- 7. The mirror's proper twin, as a map of places. -/
def twinPt (p : V3) : V3 := ⟨p.y, p.x + 2, -p.z⟩
/-- 7. Its inverse. -/
def twinInv (p : V3) : V3 := ⟨p.y - 2, p.x, -p.z⟩
/-- 7. A field carried by the twin, with one map on numbers at every place. -/
def twinField (f : Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p => f (ψ (twinInv p))

end APFOccupant.OneHand
