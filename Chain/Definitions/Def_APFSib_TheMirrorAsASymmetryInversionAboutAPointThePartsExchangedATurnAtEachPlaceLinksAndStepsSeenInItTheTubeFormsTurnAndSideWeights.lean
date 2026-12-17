/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheMirrorAsASymmetryInversionAboutAPointThePartsExchangedATurnAtEachPlaceLinksAndStepsSeenInItTheTubeFormsTurnAndSideWeights
title: The mirror as a symmetry: inversion about a point, the parts exchanged, a turn at each place, links and steps
 seen in it, the tube form's turn, and the weight on each side
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 16:21 Pacific: "We can use math to prove that a mirror is just a reflection",
 and 16:23: "Proceed", to prove that the mirror changes no weight and to test whether the mirror image obeys the same
 rule under the tube form.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. invertAbout c p: every axis turned back about the point c/2, so p goes to c - p.
 2. parityF c h psi: the field read at the inverted place, its two parts exchanged, then turned by h at each place.
 3. parityL c h L: the links seen in it: on the edge from q along an axis, h ahead minus h here, less one quarter
    turn, less the link on the inverted edge.
 4. parityStep c: a step of the world seen in it. A tick stays a tick along its axis; a making at q on a side is a
    making at the inverted place on the other side; the common knock stays; the occupant's knock at q is its knock
    at the inverted place.
 5. stagger p: x + y + z, as a quarter-turn count.
 6. tubeStagger p: x + y + z + (y + 1)/2, as a quarter-turn count (the tube form's own half count, on the second axis).
 7. tubeCentre: (1, 1, 0), twice the centre of a square that carries the tube form's flux.
 8. sideWeight s q: the weight of the number's part on side s.
 9. handFrame chi: at each place, the number read in Part 8's frame taken back (three common knocks after the frame
    undo it), its parts exchanged, turned by the staggered count there. The map at each place that takes Part 8's
    reading of the mirror to the one here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMirrorAndTheMakingsTheInversionOfSpaceInTheFrameLinksAndStepsSeenInItTheGlassCoinARunWithAnyCoinAndAWordWithNoMaking

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

/-- 1. Every axis turned back about the point `c / 2`. -/
def invertAbout (c p : V3) : V3 := ⟨c.x - p.x, c.y - p.y, c.z - p.z⟩

/-- 2. The mirror about `c / 2` with a turn `h` at each place. -/
def parityF (c : V3) (h : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  iPow (h p) (swapParts (ψ (invertAbout c p)))

/-- 3. The links seen in that mirror. -/
def parityL (c : V3) (h : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k q =>
  h (ahead k q) - h q - 1 - L k (invertAbout c (ahead k q))

/-- 4. A step of the world seen in that mirror. -/
def parityStep (c : V3) : WorldStep → WorldStep
  | .tick k => .tick k
  | .make q s => .make (invertAbout c q) (!s)
  | .knock => .knock
  | .knockAt q => .knockAt (invertAbout c q)

/-- 5. The staggered turn. -/
def stagger (p : V3) : ZMod 4 := ((p.x + p.y + p.z : ℤ) : ZMod 4)

/-- 6. The tube form's turn. -/
def tubeStagger (p : V3) : ZMod 4 := ((p.x + p.y + p.z + (p.y + 1) / 2 : ℤ) : ZMod 4)

/-- 7. Twice the centre of a square carrying the tube form's flux. -/
def tubeCentre : V3 := ⟨1, 1, 0⟩

/-- 8. The weight of a number's part on one side. -/
def sideWeight : Bool → Num4 → ℤ
  | true, q => q.r ^ 2 + q.x ^ 2
  | false, q => q.y ^ 2 + q.z ^ 2

/-- 9. The map at each place that takes Part 8's reading of the mirror to the one here. -/
def handFrame (χ : V3 → Num4) : V3 → Num4 := fun p =>
  iPow (stagger p) (swapParts (iTurn (iTurn (iTurn (frame (χ p))))))

end APFSib.Undoing
