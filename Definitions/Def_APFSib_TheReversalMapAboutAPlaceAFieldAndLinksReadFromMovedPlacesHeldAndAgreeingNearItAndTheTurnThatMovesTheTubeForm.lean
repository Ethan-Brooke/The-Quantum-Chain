/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheReversalMapAboutAPlaceAFieldAndLinksReadFromMovedPlacesHeldAndAgreeingNearItAndTheTurnThatMovesTheTubeForm
title: The reversal map about a place: a field read from moved places, held near a place, links agreeing near a
 place, the turn that carries the tube form read from moved places back to the tube form, and the reversal map
 with its line through the place
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 and 13:53 Pacific: the reflection of space is local; type the local
 version, with the reflection's line moved to where the run is. Places moved and links read from moved places
 are row 497's shiftV and pullL.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. negV c: the place c reflected through the origin.
 2. moveF c psi: the field read at places moved by c (what is at c comes to the origin).
 3. HeldNear c psi r: the field is nought outside the ball of radius r about c.
 4. AgreeNear c L L' r: the links agree in the ball of radius r about c.
 5. gaugeAt c p: half the first coordinate of c, times the half (rounded down) of one plus the second coordinate
    of p.
 6. rhoAt c psi: the reversal map with its line through c: read from places moved by c, turned back by gaugeAt c,
    reversed by rho, turned by gaugeAt c, and read from places moved back.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_LocalReversalABallOfPlacesAFieldHeldInItLinksAgreeingInItRoundsOfTheGridAndTheReversalMaps

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

/-- 1. A place reflected through the origin. -/
def negV (c : V3) : V3 := ⟨-c.x, -c.y, -c.z⟩

/-- 2. A field read at places moved by `c`. -/
def moveF (c : V3) (ψ : V3 → Num4) : V3 → Num4 := fun x => ψ (APFOne.TheHandOfAPlace.shiftV x c)

/-- 3. A field nought outside the ball of radius `r` about `c`. -/
def HeldNear (c : V3) (ψ : V3 → Num4) (r : ℕ) : Prop := HeldIn (moveF c ψ) r

/-- 4. Links agreeing in the ball of radius `r` about `c`. -/
def AgreeNear (c : V3) (L L' : Fin 3 → V3 → ZMod 4) (r : ℕ) : Prop :=
  AgreeIn (APFOne.TheHandOfAPlace.pullL c L) (APFOne.TheHandOfAPlace.pullL c L') r

/-- 5. The turn that carries the tube form read from places moved by `c` back to the tube form. -/
def gaugeAt (c : V3) (p : V3) : ZMod 4 := ((c.x / 2 * ((p.y + 1) / 2) : ℤ) : ZMod 4)

/-- 6. The reversal map with its line through `c`. -/
def rhoAt (c : V3) (ψ : V3 → Num4) : V3 → Num4 :=
  moveF (negV c) (turnAtEach (gaugeAt c) (rho (turnAtEach (fun p => -gaugeAt c p) (moveF c ψ))))

end APFSib.Undoing
