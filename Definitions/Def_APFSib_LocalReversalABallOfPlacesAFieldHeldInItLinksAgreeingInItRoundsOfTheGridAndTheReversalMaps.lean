/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_LocalReversalABallOfPlacesAFieldHeldInItLinksAgreeingInItRoundsOfTheGridAndTheReversalMaps
title: Local reversal: a ball of places about the origin, a field held in it, links that agree in it, rounds of
 the grid's ticks and their undoing, and the two reversal maps (under the tube form, and with no links)
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 Pacific: "the reflection of space is there but local - it breakks down
 due to other copntiuation profiles interfearing with it, this is why time cant be reveresed at sc ale"; and
 13:53: "yes - lets go full thhrottle here, this is very cool", to type the local version: exact reversal of a run
 whenever the links in its reach keep the reflection. The field's mirror is row 497's mirF.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. ball r p: the place p is at most r steps from the origin, counting steps along the three axes.
 2. HeldIn psi r: the field is nought at every place outside the ball of radius r.
 3. AgreeIn L L' r: the two links agree on every axis at every place of the ball of radius r.
 4. roundList: the grid's round, one tick along each axis in the grid's order 0, 1, 2.
 5. runRounds L n: n rounds of the grid through the links L. walkBackRounds L n: n rounds walked back.
 6. rho psi: the reversal map under the tube form: the frame after the relay, the first two axes exchanged, each
    place turned back by tubeTurn, one tick along the third axis through the tube form turned over, then the
    field's mirror (row 497).
 7. rhoFlat psi: the reversal map with no links: the frame after the relay, the first two axes exchanged, one
    tick along the third axis with no links. No mirror.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_UndoingATickThroughLinksTheWalkBackAFrameAtEachPlaceAndTwoAxesExchanged
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-- 1. A place at most `r` steps from the origin. -/
def ball (r : ℕ) (p : V3) : Prop := |p.x| + |p.y| + |p.z| ≤ (r : ℤ)

/-- 2. A field nought outside the ball of radius `r`. -/
def HeldIn (ψ : V3 → Num4) (r : ℕ) : Prop := ∀ p, ¬ ball r p → ψ p = ⟨0, 0, 0, 0⟩

/-- 3. Two links agreeing in the ball of radius `r`. -/
def AgreeIn (L L' : Fin 3 → V3 → ZMod 4) (r : ℕ) : Prop := ∀ k p, ball r p → L k p = L' k p

/-- 4. The grid's round. -/
def roundList : List (Fin 3) := [0, 1, 2]

/-- 5. Rounds of the grid through links. -/
def runRounds (L : Fin 3 → V3 → ZMod 4) (n : ℕ) : (V3 → Num4) → V3 → Num4 := (runTicks L roundList)^[n]

/-- 5. Rounds of the grid walked back. -/
def walkBackRounds (L : Fin 3 → V3 → ZMod 4) (n : ℕ) : (V3 → Num4) → V3 → Num4 := (walkBack L roundList)^[n]

/-- 6. The reversal map under the tube form. -/
def rho (ψ : V3 → Num4) : V3 → Num4 :=
  APFOne.TheHandOfAPlace.mirF 0
    (tickThrough 2 (negTube 2) (turnAtEach (fun p => -tubeTurn p) (swapF (atEach frame (atEach relay ψ)))))

/-- 7. The reversal map with no links. -/
def rhoFlat (ψ : V3 → Num4) : V3 → Num4 :=
  tickThrough 2 (fun _ => 0) (swapF (atEach frame (atEach relay ψ)))

end APFSib.Undoing
