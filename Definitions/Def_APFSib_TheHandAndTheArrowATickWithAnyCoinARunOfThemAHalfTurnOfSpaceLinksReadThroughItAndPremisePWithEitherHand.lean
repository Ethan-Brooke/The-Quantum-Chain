/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheHandAndTheArrowATickWithAnyCoinARunOfThemAHalfTurnOfSpaceLinksReadThroughItAndPremisePWithEitherHand
title: The hand and the arrow: a tick with any coin, a run of them, a half turn of space, links read through it, and
 premise P with either hand
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:35 Pacific: "Yes, let's close B 32", to type whether the walked-back
 round meets premise P (record 209) with the hand reversed. B32 is row 1587; P and the far-side turns are rows
 1580 to 1582.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. tickCoin c k lnk psi: a tick along axis k through links lnk with the coin c: at each place, the part with the
    axis is c of what was behind, turned by the link behind; the part against it is c of what was ahead, turned
    back by the link there. With the relay for c it is the grid's tick through links.
 2. runCoin c L ks: the ticks of the list ks, in order, each through L's links on its axis, with the coin c.
 3. halfTurn p: the place turned by a half turn of space about the line through the origin along (1, 0, -1): the
    first and third coordinates exchanged and every coordinate taken to its negative.
 4. halfTurnLinks L k q: the links read through the half turn: the link along axis k at q is the link along the
    exchanged axis, at the place before the half-turned q on it, turned over.
 5. PNamed c: premise P with the hand as named (rows 1581, 1582): carried through one tick, the far-side turn by
    the second unit is the turn by the first; through two, so is the turn by the third.
    PReversed c: P with the hand reversed (row 1587): the same with the second and third units exchanged.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OtherReflectionsAxesTurnedBackAFieldReadThroughAReflectionWithAMapAtEachPlaceTheOtherTwoExchangesAndTheRoundsTurns
import Definitions.Def_APFOne_TheAxesTurnsOnAWaysNumberFromTheFarSideTheKnockFromTheNearSideAndATickWithAGivenCoin

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.TickRule

/-- 1. A tick through links with the coin `c`. -/
def tickCoin (c : Num4 → Num4) (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  trueFrom (iPow (lnk (behind k p)) (c (ψ (behind k p)))) (iPow (-(lnk p)) (c (ψ (ahead k p))))

/-- 2. A run of ticks with the coin `c`. -/
def runCoin (c : Num4 → Num4) (L : Fin 3 → V3 → ZMod 4) : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | k :: ks, ψ => runCoin c L ks (tickCoin c k (L k) ψ)

/-- 3. A half turn of space. -/
def halfTurn (p : V3) : V3 := ⟨-p.z, -p.y, -p.x⟩

/-- 4. Links read through the half turn. -/
def halfTurnLinks (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k q =>
  -(L (swapAxis02 k) (behind (swapAxis02 k) (halfTurn q)))

/-- 5. Premise P with the hand as named. -/
def PNamed (c : Num4 → Num4) : Prop :=
  (∀ q, c (farTurn unitJ q) = farTurn unitI (c q)) ∧ (∀ q, c (c (farTurn unitK q)) = farTurn unitI (c (c q)))

/-- 5. Premise P with the hand reversed. -/
def PReversed (c : Num4 → Num4) : Prop :=
  (∀ q, c (farTurn unitK q) = farTurn unitI (c q)) ∧ (∀ q, c (c (farTurn unitJ q)) = farTurn unitI (c (c q)))

end APFSib.Undoing
